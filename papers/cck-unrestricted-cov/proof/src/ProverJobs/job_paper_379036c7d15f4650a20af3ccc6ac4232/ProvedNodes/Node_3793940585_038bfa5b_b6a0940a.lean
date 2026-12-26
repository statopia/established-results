import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1772274266_9f61a296_0ae07701
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1955152027_f64938da_f61d20a6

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
theorem two_face_sector_mass_038bfa5b : ∃ c2 : ℝ, 0 < c2 ∧
      ∀ (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r)
        (u : Fin m → Support r) (hu : ∀ a : Fin m, ‖u a‖ = 1)
        (hli : LinearIndependent ℝ u) (R : Support r → ℝ)
        (hLip : LipschitzWith 1 R) (hR : ∀ g : Support r, 1 ≤ R g),
      let S : Finset (Fin m) → Submodule ℝ (Support r) := fun I =>
        Submodule.span ℝ (u '' (I : Set (Fin m)))
      (∀ (g : Support r) (j l : Fin m), j < l →
        ‖(S {j, l}).starProjection g‖ ≤ R g) →
      let F : (Fin m → ℝ) → ℝ := fun b => (standardLaw r).real (region u b 0)
      let F1 : Fin m → (Fin m → ℝ) → ℝ := fun j b =>
        deriv (fun t : ℝ => F (Function.update b j t)) (b j)
      let F2 : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun j l b =>
        deriv (fun t : ℝ => F1 j (Function.update b l t)) (b l)
      let rho : Fin m → Fin m → ℝ := fun j l => Inner.inner ℝ (u j) (u l)
      let E : (Fin m → ℝ) → Fin m → Fin m → Set (Support r) := fun b j l =>
        {g | ∃ (x y : Support r) (s t : ℝ),
          g = x + y ∧
          Inner.inner ℝ (u j) x = b j ∧ Inner.inner ℝ (u l) x = b l ∧
          (∀ a : Fin m, a ∉ ({j, l} : Finset (Fin m)) →
            Inner.inner ℝ (u a) x < b a) ∧
          y = s • u j + t • u l ∧ 0 < s ∧ 0 < t ∧
          0 < ‖y‖ ∧ ‖y‖ < 1 / (4 * R x)}
      ∀ (b : Fin m → ℝ) (j l : Fin m), j < l →
        MeasurableSet (E b j l) ∧
        c2 * (1 - rho j l) * |b j + b l| * F2 j l b ≤
          ∫ g, (E b j l).indicator (fun w : Support r => R w ^ (3 : ℕ)) g
            ∂(standardLaw r) := by
  /- @proof-region region.target-node.session.fed36c319fffd475 begin -/
  classical
  refine ⟨Real.exp (-1) / 2048, by positivity, ?_⟩
  intro m r hm hr u hu hli R hLip hR S hproj F F1 F2 rho E b j l hjl
  have hne : j ≠ l := ne_of_lt hjl
  let I : Finset (Fin m) := {j, l}
  let U : Submodule ℝ (Support r) := S I
  let z : Support r := Classical.epsilon (fun x : Support r =>
    x ∈ U ∧ ∀ i : Fin m, i ∈ I → Inner.inner ℝ (u i) x = b i)
  let P : Support r →L[ℝ] Support r := U.starProjection
  let Q : Support r →L[ℝ] Support r := U.orthogonal.starProjection
  let A : Set (Support r) := {h | ∀ a : Fin m, a ∉ I →
    Inner.inner ℝ (u a) (z + h) < b a}
  let ν : Measure (Support r) := Measure.map Q (standardLaw r)
  let d : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2)
  obtain ⟨hSmooth, hcenters, hFirst, hseconds⟩ :=
    gaussian_boundary_calculus_9f61a296 m r (by omega) (by omega) u hu hli
  have hcard : I.card = 2 := by simp [I, hne]
  have hzdata : (z ∈ U ∧ ∀ i : Fin m, i ∈ I → Inner.inner ℝ (u i) z = b i) ∧
      ∀ x : Support r, (x ∈ U ∧ ∀ i : Fin m, i ∈ I →
        Inner.inner ℝ (u i) x = b i) → x = z :=
    hcenters b I (Or.inr hcard)
  have hF2 : F2 j l b = (d / Real.sqrt (1 - (rho j l) ^ 2)) * ν.real A :=
    (hseconds b j l hne).1
  clear hSmooth hcenters hFirst hseconds
  have hPadd (g : Support r) : P g + Q g = g :=
    Submodule.starProjection_add_starProjection_orthogonal g
  have huj : u j ∈ U := Submodule.subset_span ⟨j, by simp [I], rfl⟩
  have hul : u l ∈ U := Submodule.subset_span ⟨l, by simp [I], rfl⟩
  have hzj : Inner.inner ℝ (u j) z = b j := hzdata.1.2 j (by simp [I])
  have hzl : Inner.inner ℝ (u l) z = b l := hzdata.1.2 l (by simp [I])
  let p : ℝ := rho j l
  let v : Support r := u l - p • u j
  let k : ℝ := ‖v‖
  let w : Support r := k⁻¹ • v
  have hvne : v ≠ 0 := by
    intro hzv
    have heq : (1 : ℝ) • u l = p • u j := by
      simpa [v, sub_eq_zero] using hzv
    exact hne (hli.eq_of_smul_apply_eq_smul_apply 1 p l j one_ne_zero heq).symm
  have hk : 0 < k := norm_pos_iff.mpr hvne
  have hujj : Inner.inner ℝ (u j) (u j) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hull : Inner.inner ℝ (u l) (u l) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvorth : Inner.inner ℝ (u j) v = 0 := by
    change Inner.inner ℝ (u j) (u l - p • u j) = 0
    rw [inner_sub_right, real_inner_smul_right, hujj]
    change p - p * 1 = 0
    ring
  have hworth : Inner.inner ℝ (u j) w = 0 := by
    change Inner.inner ℝ (u j) (k⁻¹ • v) = 0
    rw [real_inner_smul_right, hvorth, mul_zero]
  have hwn : ‖w‖ = 1 := by
    change ‖k⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    change k⁻¹ * k = 1
    field_simp
  have hkv : k • w = v := by
    change k • (k⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hlu : u l = p • u j + k • w := by
    rw [hkv]
    change u l = p • u j + (u l - p • u j)
    abel
  have hksq : k ^ 2 = 1 - p ^ 2 := by
    rw [show k ^ 2 = Inner.inner ℝ v v from (real_inner_self_eq_norm_sq v).symm]
    change Inner.inner ℝ (u l - p • u j) v = 1 - p ^ 2
    rw [inner_sub_left, real_inner_smul_left, hvorth, mul_zero, sub_zero]
    change Inner.inner ℝ (u l) (u l - p • u j) = 1 - p ^ 2
    rw [inner_sub_right, real_inner_smul_right, hull, real_inner_comm (u j) (u l)]
    change 1 - p * p = 1 - p ^ 2
    ring
  have hksqrt : Real.sqrt (1 - (rho j l) ^ 2) = k := by
    change Real.sqrt (1 - p ^ 2) = k
    rw [← hksq, Real.sqrt_sq hk.le]
  have hwU : w ∈ U := U.smul_mem _ (U.sub_mem hul (U.smul_mem _ huj))
  have hU : U = Submodule.span ℝ ({u j, w} : Set (Support r)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change i ∈ I at hi
      have hi' : i = j ∨ i = l := by simpa [I] using hi
      rcases hi' with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · rw [hlu]
        apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro x hx
      rcases (show x = u j ∨ x = w by simpa using hx) with rfl | rfl
      · exact huj
      · exact hwU
  obtain ⟨hGauss, hsplit⟩ := standard_law_pair_split_f64938da r (by omega)
  letI : IsGaussian (standardLaw r) := hGauss
  let T : Support r → (ℝ × ℝ) × Support r := fun g =>
    ((Inner.inner ℝ (u j) g, Inner.inner ℝ w g), Q g)
  let γ : Measure ℝ := gaussianReal 0 1
  have hTlaw : Measure.map T (standardLaw r) = (γ.prod γ).prod ν :=
    hsplit (u j) w U (hu j) hwn hworth hU
  let B : Support r → ℝ × ℝ := fun g => (Inner.inner ℝ (u j) g, Inner.inner ℝ w g)
  let C : ℝ × ℝ → Support r := fun q => q.1 • u j + q.2 • w
  have hwj : Inner.inner ℝ w (u j) = 0 := by rw [real_inner_comm, hworth]
  have hww : Inner.inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hwn]; norm_num
  have hBC (q : ℝ × ℝ) : B (C q) = q := by
    apply Prod.ext
    · change Inner.inner ℝ (u j) (q.1 • u j + q.2 • w) = q.1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hujj, hworth]
      ring
    · change Inner.inner ℝ w (q.1 • u j + q.2 • w) = q.2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hwj, hww]
      ring
  have hCmem (q : ℝ × ℝ) : C q ∈ U := U.add_mem (U.smul_mem _ huj) (U.smul_mem _ hwU)
  have hPF (g : Support r) : P g = C (B g) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (hCmem (B g))
    apply (Submodule.mem_orthogonal U _).2
    intro a ha
    rw [hU] at ha
    have hb := hBC (B g)
    have hb₁ := congrArg Prod.fst hb
    have hb₂ := congrArg Prod.snd hb
    change Inner.inner ℝ (u j) (C (B g)) = Inner.inner ℝ (u j) g at hb₁
    change Inner.inner ℝ w (C (B g)) = Inner.inner ℝ w g at hb₂
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases (show a = u j ∨ a = w by simpa using ha) with rfl | rfl
      · rw [inner_sub_right, hb₁, sub_self]
      · rw [inner_sub_right, hb₂, sub_self]
    | zero => simp
    | add x y hx hy ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x hx ih => rw [real_inner_smul_left, ih, mul_zero]
  have hQmem (g : Support r) : Q g ∈ U.orthogonal :=
    Submodule.starProjection_apply_mem U.orthogonal g
  have hPself {g : Support r} (hg : g ∈ U) : P g = g :=
    Submodule.starProjection_mem_subspace_eq_self ⟨g, hg⟩
  have hQinner (g a : Support r) (ha : a ∈ U) : Inner.inner ℝ a (Q g) = 0 :=
    (Submodule.mem_orthogonal U _).mp (hQmem g) a ha
  let X : Support r → Support r := fun g => z + Q g
  let Y : Support r → Support r := fun g => P g - z
  let tc : Support r → ℝ := fun g => (B (Y g)).2 / k
  let sc : Support r → ℝ := fun g => (B (Y g)).1 - p * tc g
  have hYmem (g : Support r) : Y g ∈ U :=
    U.sub_mem (Submodule.starProjection_apply_mem U g) hzdata.1.1
  have hYcoeff (g : Support r) : Y g = sc g • u j + tc g • u l := by
    have ht : tc g * k = (B (Y g)).2 := div_mul_cancel₀ _ hk.ne'
    conv_rhs => rw [hlu]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, ht]
    have hs : sc g + tc g * p = (B (Y g)).1 := by
      change (B (Y g)).1 - p * tc g + tc g * p = (B (Y g)).1
      ring
    rw [hs]
    exact ((hPself (hYmem g)).symm.trans (hPF (Y g)))
  have hXY (g : Support r) : X g + Y g = g := by
    change z + Q g + (P g - z) = g
    calc
      z + Q g + (P g - z) = P g + Q g := by abel
      _ = g := hPadd g
  have hE (g : Support r) : g ∈ E b j l ↔
      Q g ∈ A ∧ (0 < sc g ∧ (0 < tc g ∧
      (0 < ‖Y g‖ ∧ ‖Y g‖ < 1 / (4 * R (X g))))) := by
    simp only [E, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, y, s, t, hg, hxj, hxl, hxA, hy, hs, ht, hyn, hyr⟩
      have hyU : y ∈ U := hy ▸ U.add_mem (U.smul_mem s huj) (U.smul_mem t hul)
      have hxP : P x = z := by
        apply hzdata.2
        refine ⟨Submodule.starProjection_apply_mem U x, ?_⟩
        intro a ha
        rcases (show a = j ∨ a = l by simpa [I] using ha) with rfl | rfl
        · rw [← Submodule.inner_starProjection_left_eq_right U, hPself huj, hxj]
        · rw [← Submodule.inner_starProjection_left_eq_right U, hPself hul, hxl]
      have hyY : Y g = y := by
        change P g - z = y
        rw [hg, map_add, hxP, hPself hyU]
        abel
      have hxX : X g = x := by
        have he := hXY g
        rw [hyY] at he
        exact add_right_cancel (he.trans hg)
      have hcoords : B (Y g) = (s + t * p, t * k) := by
        rw [hyY, hy, hlu, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        exact hBC (s + t * p, t * k)
      have het : tc g = t := by
        change (B (Y g)).2 / k = t
        rw [hcoords]
        exact mul_div_cancel_right₀ t hk.ne'
      have hes : sc g = s := by
        change (B (Y g)).1 - p * tc g = s
        rw [hcoords, het]
        ring
      exact ⟨show ∀ a, a ∉ I → Inner.inner ℝ (u a) (X g) < b a by rw [hxX]; exact hxA,
        hes.symm ▸ hs, het.symm ▸ ht, hyY.symm ▸ hyn, by simpa [hyY, hxX] using hyr⟩
    · rintro ⟨hgA, hs, ht, hyn, hyr⟩
      refine ⟨X g, Y g, sc g, tc g, (hXY g).symm, ?_, ?_, hgA, hYcoeff g, hs, ht, hyn, hyr⟩
      · change Inner.inner ℝ (u j) (z + Q g) = b j
        rw [inner_add_right, hzj, hQinner g _ huj, add_zero]
      · change Inner.inner ℝ (u l) (z + Q g) = b l
        rw [inner_add_right, hzl, hQinner g _ hul, add_zero]
  have hA : MeasurableSet A := by
    have heq : A = ⋂ a : {a : Fin m // a ∉ I}, {h : Support r |
        Inner.inner ℝ (u a.val) (z + h) < b a.val} := by
      ext h
      simp only [A, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    rw [heq]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_lt (continuous_const.inner (continuous_const.add continuous_id)).measurable
      measurable_const
  have hXcont : Continuous X := continuous_const.add Q.continuous
  have hYcont : Continuous Y := P.continuous.sub continuous_const
  have hBcont : Continuous B := (continuous_const.inner continuous_id).prodMk
    (continuous_const.inner continuous_id)
  have htccont : Continuous tc := (continuous_snd.comp (hBcont.comp hYcont)).div
    continuous_const (fun _ => hk.ne')
  have hsccont : Continuous sc := (continuous_fst.comp (hBcont.comp hYcont)).sub
    (continuous_const.mul htccont)
  have hηcont : Continuous (fun g => 1 / (4 * R (X g))) := continuous_const.div
    (continuous_const.mul (hLip.continuous.comp hXcont)) (fun g => by linarith [hR (X g)])
  have hEmeas : MeasurableSet (E b j l) := by
    have heq : E b j l = Q ⁻¹' A ∩ ({g | 0 < sc g} ∩ ({g | 0 < tc g} ∩
        ({g | 0 < ‖Y g‖} ∩ {g | ‖Y g‖ < 1 / (4 * R (X g))}))) := by
      ext g
      exact hE g
    rw [heq]
    exact (Q.continuous.measurable hA).inter ((measurableSet_lt measurable_const hsccont.measurable).inter
      ((measurableSet_lt measurable_const htccont.measurable).inter
      ((measurableSet_lt measurable_const hYcont.norm.measurable).inter
      (measurableSet_lt hYcont.norm.measurable hηcont.measurable))))
  refine ⟨hEmeas, ?_⟩
  have hLip' (x y : Support r) : |R x - R y| ≤ ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul x y
  have hRupper (g : Support r) : ‖R g‖ ≤ R 0 + ‖g‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hR g])]
    have hb := (le_abs_self (R g - R 0)).trans (hLip' g 0)
    rw [sub_zero] at hb
    linarith
  have hMoment : MemLp (fun g : Support r => R 0 + ‖g‖) 3 (standardLaw r) :=
    (memLp_const (R 0)).add ((IsGaussian.memLp_id (standardLaw r) 3 (by norm_num)).norm)
  have hRp : MemLp R 3 (standardLaw r) :=
    hMoment.mono' hLip.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hRupper)
  have hRint : Integrable (fun g => R g ^ (3 : ℕ)) (standardLaw r) := by
    have hh := hRp.integrable_norm_pow (p := 3) (by decide)
    convert hh using 1
    funext g
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hR g] : 0 ≤ R g)]
  let f : Support r → ℝ := (E b j l).indicator (fun g => R g ^ (3 : ℕ))
  have hfint : Integrable f (standardLaw r) := hRint.indicator hEmeas
  have hfmeas : Measurable f := (hLip.continuous.pow 3).measurable.indicator hEmeas
  have hfnonneg (g : Support r) : 0 ≤ f g := by
    by_cases hg : g ∈ E b j l
    · change 0 ≤ (E b j l).indicator (fun a => R a ^ (3 : ℕ)) g
      rw [Set.indicator_of_mem hg]
      exact pow_nonneg (by linarith [hR g]) _
    · change 0 ≤ (E b j l).indicator (fun a => R a ^ (3 : ℕ)) g
      rw [Set.indicator_of_notMem hg]
  let D : (ℝ × ℝ) × Support r → Support r := fun q => C q.1 + q.2
  have hCcont : Continuous C := (continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const)
  have hDcont : Continuous D := (hCcont.comp continuous_fst).add continuous_snd
  have hTcont : Continuous T := hBcont.prodMk Q.continuous
  have hDT (g : Support r) : D (T g) = g := by
    change C (B g) + Q g = g
    rw [← hPF, hPadd]
  let fD : (ℝ × ℝ) × Support r → ℝ := f ∘ D
  have hfDmeas : Measurable fD := hfmeas.comp hDcont.measurable
  have hfDint : Integrable fD ((γ.prod γ).prod ν) := by
    rw [← hTlaw, integrable_map_measure hfDmeas.aestronglyMeasurable hTcont.measurable.aemeasurable]
    convert hfint using 1
    funext g
    exact congrArg f (hDT g)
  have hIntEq : (∫ g, f g ∂(standardLaw r)) = ∫ q, fD q ∂((γ.prod γ).prod ν) := by
    rw [← hTlaw, integral_map hTcont.measurable.aemeasurable hfDmeas.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => (congrArg f (hDT g)).symm)
  change _ ≤ ∫ g, f g ∂(standardLaw r)
  rw [hIntEq]
  have hCnorm (q : ℝ × ℝ) : ‖C q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    have hb₁ := congrArg Prod.fst (hBC q)
    have hb₂ := congrArg Prod.snd (hBC q)
    change Inner.inner ℝ (u j) (C q) = q.1 at hb₁
    change Inner.inner ℝ w (C q) = q.2 at hb₂
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; change q.1 • u j + q.2 • w
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hb₁, hb₂]
    ring
  let N : ℝ := ‖u j + u l‖
  let β : ℝ := k / N
  have hsumvec : u j + u l = C (1 + p, k) := by
    change u j + u l = (1 + p) • u j + k • w
    conv_lhs => rhs; rw [hlu]
    rw [add_smul, one_smul, add_assoc]
  have hNsq : N ^ 2 = 2 * (1 + p) := by
    change ‖u j + u l‖ ^ 2 = _
    rw [hsumvec, hCnorm]
    nlinarith only [hksq]
  have hNgeK : k ≤ N := by
    have hh := abs_real_inner_le_norm w (u j + u l)
    rw [hsumvec] at hh
    have he := congrArg Prod.snd (hBC (1 + p, k))
    change Inner.inner ℝ w (C (1 + p, k)) = k at he
    rwa [he, abs_of_pos hk, hwn, one_mul, ← hsumvec] at hh
  have hN : 0 < N := hk.trans_le hNgeK
  have hβ : 0 < β := div_pos hk hN
  have hβle : β ≤ 1 := (div_le_iff₀ hN).2 (by simpa using hNgeK)
  have hpN : p ≤ N := by
    have hh := abs_real_inner_le_norm (u j) (u j + u l)
    rw [hsumvec] at hh
    have he := congrArg Prod.fst (hBC (1 + p, k))
    change Inner.inner ℝ (u j) (C (1 + p, k)) = 1 + p at he
    rw [he, hu, one_mul, ← hsumvec] at hh
    exact (by linarith : p ≤ 1 + p).trans ((le_abs_self _).trans hh)
  have hcoef : (1 - p) * |b j + b l| / k ≤ 2 * β * ‖z‖ := by
    have habs := abs_real_inner_le_norm (u j + u l) z
    rw [inner_add_left, hzj, hzl] at habs
    have hp1 : 0 ≤ 1 - p := by
      have hh := abs_real_inner_le_norm (u j) (u l)
      rw [hu, hu, one_mul] at hh
      exact sub_nonneg.mpr ((le_abs_self p).trans hh)
    have hprod : (1 - p) * N ^ 2 = 2 * k ^ 2 := by
      rw [hNsq, hksq]
      ring
    have hcoef' : (1 - p) * N / k = 2 * β := by
      change (1 - p) * N / k = 2 * (k / N)
      field_simp [hk.ne', hN.ne']
      nlinarith only [hprod]
    calc
      (1 - p) * |b j + b l| / k ≤ (1 - p) * (N * ‖z‖) / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hp1) hk.le
      _ = ((1 - p) * N / k) * ‖z‖ := by ring
      _ = 2 * β * ‖z‖ := by rw [hcoef']
  have hzC : C (B z) = z := (hPF z).symm.trans (hPself hzdata.1.1)
  have hDbase (q : ℝ × ℝ) (h : Support r) : D (q, h) = C q + h := rfl
  let L : Support r → ℝ := fun h => 1 / (16 * R (z + h))
  let box : Support r → Set (ℝ × ℝ) := fun h =>
    Set.Ioo ((B z).1 + L h) ((B z).1 + 2 * L h) ×ˢ
      Set.Ioo (B z).2 ((B z).2 + β * L h)
  have hLpos (h : Support r) : 0 < L h := by
    change 0 < 1 / (16 * R (z + h))
    exact div_pos one_pos (by linarith [hR (z + h)])
  have hboxgeom (h : Support r) (hh : h ∈ U.orthogonal) (ha : h ∈ A)
      (q : ℝ × ℝ) (hq : q ∈ box h) :
      D (q, h) ∈ E b j l ∧ R (z + h) ^ 3 / 4 ≤ fD (q, h) ∧
        -(‖z‖ ^ 2) / 2 - 1 ≤ -(q.1 ^ 2 + q.2 ^ 2) / 2 := by
    let x := z + h
    let a₁ := q.1 - (B z).1
    let a₂ := q.2 - (B z).2
    let y := C (a₁, a₂)
    have hq' : ((B z).1 + L h < q.1 ∧ q.1 < (B z).1 + 2 * L h) ∧
        ((B z).2 < q.2 ∧ q.2 < (B z).2 + β * L h) := hq
    have ha₁ : L h < a₁ ∧ a₁ < 2 * L h := by dsimp [a₁]; constructor <;> linarith [hq'.1.1, hq'.1.2]
    have ha₂ : 0 < a₂ ∧ a₂ < β * L h := by dsimp [a₂]; constructor <;> linarith [hq'.2.1, hq'.2.2]
    have ha₁pos : 0 < a₁ := (hLpos h).trans ha₁.1
    have hCy : C q = z + y := by
      have hsum₁ : q.1 = (B z).1 + a₁ := by dsimp [a₁]; ring
      have hsum₂ : q.2 = (B z).2 + a₂ := by dsimp [a₂]; ring
      have he : C q = C (B z) + y := by
        change q.1 • u j + q.2 • w = ((B z).1 • u j + (B z).2 • w) + (a₁ • u j + a₂ • w)
        conv_lhs => rw [hsum₁, hsum₂, add_smul, add_smul]
        abel
      rwa [hzC] at he
    have hgxy : D (q, h) = x + y := by
      rw [hDbase, hCy]
      change z + y + h = z + h + y
      abel
    have hyn : 0 < ‖y‖ := by
      have he := hCnorm (a₁, a₂)
      change ‖y‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 at he
      nlinarith [sq_nonneg a₂, sq_pos_of_pos ha₁pos, norm_nonneg y]
    have hyeta : ‖y‖ < 1 / (4 * R x) := by
      have hnorm : ‖y‖ ≤ a₁ + a₂ := by
        change ‖a₁ • u j + a₂ • w‖ ≤ a₁ + a₂
        calc
          _ ≤ ‖a₁ • u j‖ + ‖a₂ • w‖ := norm_add_le ..
          _ = _ := by rw [norm_smul, norm_smul, hu, hwn, Real.norm_eq_abs, Real.norm_eq_abs,
                      abs_of_pos ha₁pos, abs_of_pos ha₂.1, mul_one, mul_one]
      have hh₂ := mul_le_mul_of_nonneg_right hβle (hLpos h).le
      have hfour : 4 * L h = 1 / (4 * R x) := by
        change 4 * (1 / (16 * R x)) = _
        ring
      rw [← hfour]
      linarith [ha₁.2, ha₂.2, hLpos h]
    let t := a₂ / k
    let s := a₁ - p * t
    have ht : 0 < t := div_pos ha₂.1 hk
    have htL : t < L h / N := by
      apply (div_lt_iff₀ hk).2
      calc
        a₂ < β * L h := ha₂.2
        _ = L h / N * k := by dsimp [β]; ring
    have hNmul : N * (L h / N) = L h := by field_simp
    have hs : 0 < s := by
      have hh₁ := mul_le_mul_of_nonneg_right hpN ht.le
      have hh₂ := mul_lt_mul_of_pos_left htL hN
      change 0 < a₁ - p * t
      linarith [ha₁.1]
    have hyeq : y = s • u j + t • u l := by
      have htk : t * k = a₂ := div_mul_cancel₀ _ hk.ne'
      have hsp : s + t * p = a₁ := by dsimp [s]; ring
      conv_rhs => rw [hlu]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, htk, hsp]
    have horth (a : Support r) (ha : a ∈ U) : Inner.inner ℝ a h = 0 :=
      (Submodule.mem_orthogonal U h).mp hh a ha
    have hE' : D (q, h) ∈ E b j l := by
      refine ⟨x, y, s, t, hgxy, ?_, ?_, ha, hyeq, hs, ht, hyn, hyeta⟩
      · change Inner.inner ℝ (u j) (z + h) = b j
        rw [inner_add_right, hzj, horth _ huj, add_zero]
      · change Inner.inner ℝ (u l) (z + h) = b l
        rw [inner_add_right, hzl, horth _ hul, add_zero]
    have hRx : 0 < R x := by linarith [hR x]
    have hε : ‖y‖ * R x < 1 / 4 := by
      have he := (lt_div_iff₀ (show 0 < 4 * R x by positivity)).1 hyeta
      linarith
    have hyn₁ : ‖y‖ < 1 / 4 := by
      have hh := mul_le_mul_of_nonneg_left (hR x) hyn.le
      linarith
    have hRz : ‖z‖ ≤ R x := by
      have he : P x = z := by
        apply Submodule.eq_starProjection_of_mem_orthogonal hzdata.1.1
        change z + h - z ∈ U.orthogonal
        rw [add_sub_cancel_left]
        exact hh
      have he' : ‖P x‖ ≤ R x := hproj x j l hjl
      rwa [he] at he'
    refine ⟨hE', ?_, ?_⟩
    · have hbound := (le_abs_self (R x - R (D (q, h)))).trans (hLip' x (D (q,h)))
      rw [hgxy] at hbound
      have he : x - (x + y) = -y := by abel
      rw [he, norm_neg, ← hgxy] at hbound
      have hlow : (3 / 4 : ℝ) * R x ≤ R (D (q,h)) := by linarith [hR x]
      change R x ^ 3 / 4 ≤ (E b j l).indicator (fun g => R g ^ (3 : ℕ)) (D (q,h))
      rw [Set.indicator_of_mem hE']
      have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4 : ℝ) * R x) hlow 3
      have hRx3 : 0 ≤ R x ^ 3 := pow_nonneg hRx.le 3
      nlinarith only [hpw, hRx3]
    · have hzY : Inner.inner ℝ z y ≤ 1 / 4 := by
        have he := (le_abs_self _).trans (abs_real_inner_le_norm z y)
        have hprod := mul_le_mul_of_nonneg_right hRz hyn.le
        linarith
      have hnormid : q.1 ^ 2 + q.2 ^ 2 = ‖z‖ ^ 2 + 2 * Inner.inner ℝ z y + ‖y‖ ^ 2 := by
        rw [← hCnorm, hCy, ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right z z y, inner_add_right y z y, real_inner_comm y z,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      have hy2 : ‖y‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hyn.le hyn₁.le 2
      linarith
  let K : ℝ := d * Real.exp (-1)
  have hK : 0 < K := by dsimp [K, d]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hPdf (q : ℝ × ℝ) :
      gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2 =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)) := by
    rw [gaussianPDF_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : 0 ≤ (2 : ℝ) * Real.pi := by positivity
    have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, ← pow_two, Real.sq_sqrt hpi]
    calc
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(q.1 ^ 2) / 2) * Real.exp (-(q.2 ^ 2) / 2)) := by ring
      _ = _ := by
        rw [hsq, ← Real.exp_add]
        congr 2
        ring
  have hboxmeas (h : Support r) : MeasurableSet (box h) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hboxvol (h : Support r) : ((volume : Measure ℝ).prod volume) (box h) =
      ENNReal.ofReal (β * L h ^ 2) := by
    change ((volume : Measure ℝ).prod volume)
      (Set.Ioo ((B z).1 + L h) ((B z).1 + 2 * L h) ×ˢ
        Set.Ioo (B z).2 ((B z).2 + β * L h)) = _
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h₁ : (B z).1 + 2 * L h - ((B z).1 + L h) = L h := by ring
    have h₂ : (B z).2 + β * L h - (B z).2 = β * L h := by ring
    rw [h₁, h₂, ← ENNReal.ofReal_mul (hLpos h).le]
    congr 1
    ring
  have hboxmass (h : Support r) (hh : h ∈ U.orthogonal) (ha : h ∈ A) :
      K * (β * L h ^ 2) ≤ (γ.prod γ).real (box h) := by
    have hEq : γ.prod γ = ((volume : Measure ℝ).prod volume).withDensity
        (fun q => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2) := by
      change (gaussianReal 0 1).prod (gaussianReal 0 1) = _
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
    have hmass : ENNReal.ofReal (K * (β * L h ^ 2)) ≤ (γ.prod γ) (box h) := by
      rw [hEq, withDensity_apply _ (hboxmeas h), ENNReal.ofReal_mul hK.le, ← hboxvol h,
        ← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) (hboxmeas h)] with q hq
      rw [hPdf]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(‖z‖ ^ 2) / 2 - 1) ≤ Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2) :=
        Real.exp_le_exp.mpr (hboxgeom h hh ha q hq).2.2
      have hke : K = (2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2 - 1) := by
        dsimp [K, d]
        rw [sub_eq_add_neg, Real.exp_add]
        ring
      rw [hke]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have he := ENNReal.toReal_mono (measure_ne_top (γ.prod γ) (box h)) hmass
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    exact he
  have hνsupp : ∀ᵐ h ∂ν, h ∈ U.orthogonal := by
    rw [ae_iff]
    change (Measure.map Q (standardLaw r)) ((U.orthogonal : Set (Support r))ᶜ) = 0
    rw [Measure.map_apply Q.continuous.measurable U.isClosed_orthogonal.measurableSet.compl]
    have he : Q ⁻¹' ((U.orthogonal : Set (Support r))ᶜ) = ∅ := by
      ext g
      exact ⟨fun hg => (hg (hQmem g)).elim, False.elim⟩
    rw [he, measure_empty]
  let J : ℝ := K * β * ‖z‖ / 1024
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hInner (h : Support r) (hh : h ∈ U.orthogonal) (ha : h ∈ A)
      (hint : Integrable (fun q : ℝ × ℝ => fD (q, h)) (γ.prod γ)) :
      J ≤ ∫ q, fD (q, h) ∂(γ.prod γ) := by
    let M : ℝ := R (z + h)
    have hM : 0 < M := by change 0 < R (z + h); linarith [hR (z + h)]
    have hMp : ‖z‖ ≤ M := by
      have he : P (z + h) = z := by
        apply Submodule.eq_starProjection_of_mem_orthogonal hzdata.1.1
        rwa [add_sub_cancel_left]
      have he' : ‖P (z + h)‖ ≤ M := hproj (z + h) j l hjl
      rwa [he] at he'
    have hfun : (box h).indicator (fun _ : ℝ × ℝ => M ^ 3 / 4) ≤ fun q => fD (q, h) := by
      intro q
      by_cases hq : q ∈ box h
      · rw [Set.indicator_of_mem hq]
        exact (hboxgeom h hh ha q hq).2.1
      · rw [Set.indicator_of_notMem hq]
        exact hfnonneg (D (q, h))
    have hmono := integral_mono ((integrable_const (M ^ 3 / 4)).indicator (hboxmeas h)) hint hfun
    rw [integral_indicator (hboxmeas h), setIntegral_const, smul_eq_mul] at hmono
    calc
      J ≤ K * β * M / 1024 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMp (by positivity)) (by norm_num)
      _ = (K * (β * L h ^ 2)) * (M ^ 3 / 4) := by
        change K * β * M / 1024 = K * (β * (1 / (16 * M)) ^ 2) * (M ^ 3 / 4)
        field_simp [hM.ne'] <;> ring
      _ ≤ (γ.prod γ).real (box h) * (M ^ 3 / 4) :=
        mul_le_mul_of_nonneg_right (hboxmass h hh ha) (by positivity)
      _ ≤ _ := hmono
  have hsections := ((integrable_prod_iff' hfDmeas.aestronglyMeasurable).1 hfDint).1
  have houter := hfDint.integral_prod_right
  have houterlb : (A.indicator fun _ => J) ≤ᶠ[ae ν]
      (fun h => ∫ q, fD (q, h) ∂(γ.prod γ)) := by
    filter_upwards [hνsupp, hsections] with h hh hint
    by_cases ha : h ∈ A
    · rw [Set.indicator_of_mem ha]
      exact hInner h hh ha hint
    · rw [Set.indicator_of_notMem ha]
      exact integral_nonneg fun q => hfnonneg (D (q, h))
  have hmass := integral_mono_ae ((integrable_const J).indicator hA) houter houterlb
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul] at hmass
  rw [integral_prod_symm _ hfDint]
  refine le_trans ?_ hmass
  rw [hF2, hksqrt]
  have hνnonneg : 0 ≤ ν.real A := ENNReal.toReal_nonneg
  change Real.exp (-1) / 2048 * (1 - p) * |b j + b l| * (d / k * ν.real A) ≤ ν.real A * J
  calc
    _ = (1 - p) * |b j + b l| / k * (K / 2048 * ν.real A) := by dsimp [K]; ring
    _ ≤ (2 * β * ‖z‖) * (K / 2048 * ν.real A) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by dsimp [J]; ring
  /- @proof-region region.target-node.session.fed36c319fffd475 end -/

end

end Statlib.Imported

