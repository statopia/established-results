import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

set_option maxHeartbeats 400000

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

theorem paper_379036c7d15f4650a20af3ccc6ac4232 :
    ∀ C0 : ℝ, 0 < C0 →
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n p r : ℕ) (u : Fin (p + p) → Support r)
        (zeta0 : Fin n → Ω → Support r) (V0 G : Ω → Support r)
        (delta kappa sigma : ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ j : Fin (p + p), ‖u j‖ = 1) → LinearIndependent ℝ u →
        (∀ i : Fin n, Measurable (zeta0 i)) → iIndepFun zeta0 P →
        (∀ i : Fin n, MemLp (zeta0 i) 2 P) →
        (∀ i : Fin n, (∫ ω, zeta0 i ω ∂P) = 0) →
        (∀ q k : Fin r,
          (∑ i : Fin n, ∫ ω,
            let z := EuclideanSpace.equiv (Fin r) ℝ (zeta0 i ω)
            z q * z k ∂P) = (1 : Matrix (Fin r) (Fin r) ℝ) q k) →
        (∀ i : Fin n, ∀ᵐ ω ∂P,
          ∀ j : Fin (p + p), |Inner.inner ℝ (u j) (zeta0 i ω)| ≤ delta) →
        Measurable V0 → 1 ≤ kappa →
        (∀ (a : Fin (p + p) → ℝ) (s : ℝ), 0 < s →
          P.real (V0 ⁻¹' (region u a s \ region u a (-s))) ≤
            C0 * kappa * (s + delta)) →
        Measurable G → Measure.map G P = standardLaw r → IndepFun V0 G P →
        0 < sigma →
        ∀ a : Fin (p + p) → ℝ,
          let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
          (∫ ω, |traceDerivative P G u (fun j : Fin (p + p) =>
            (a j - Inner.inner ℝ (u j) (V0 ω)) / sigma)| ∂P) ≤
            C * kappa * (sigma * L + delta * L ^ ((3 : ℝ) / 2))
:= by
  /- @proof-region region.root.454ab4fa619e begin -/
  intro C0 hC0
  obtain ⟨M, hM, moments⟩ := gaussian_projection_radius_moments_393763b4
  obtain ⟨c1, hc1, facet⟩ := facet_tube_mass_e13d6dec
  obtain ⟨c2, hc2, sector⟩ := two_face_sector_mass_038bfa5b
  let c : ℝ := min c1 c2
  have hc : 0 < c := lt_min hc1 hc2
  refine ⟨c⁻¹ * C0 * M, by positivity, ?_⟩
  intro Ω _ P _ n p r u zeta0 V0 G delta kappa sigma hn hp hd hu hli
    hzeta hind hlp hmean hcov henv hV hk hshell hG hLaw hVG hs a
  dsimp only
  let m := p + p
  have hm : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hr : 0 < r := by
    by_contra! h
    have hzero : r = 0 := by omega
    subst r
    have hEq : u ⟨0, hm⟩ = 0 := Subsingleton.elim _ _
    simpa [hEq] using hu ⟨0, hm⟩
  let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
  let R : Support r → ℝ := fun g =>
    1 + max (⨆ j : Fin m, |Inner.inner ℝ (u j) g|)
      (⨆ jl : {q : Fin m × Fin m // q.1 < q.2},
        ‖(Submodule.span ℝ {u jl.val.1, u jl.val.2}).starProjection g‖)
  have hMom : Integrable (fun ω => R (G ω) ^ (2 : ℕ)) P ∧
      Integrable (fun ω => R (G ω) ^ (3 : ℕ)) P ∧
      (∫ ω, R (G ω) ^ (2 : ℕ) ∂P) ≤ M * L ∧
      (∫ ω, R (G ω) ^ (3 : ℕ) ∂P) ≤ M * L ^ ((3 : ℝ) / 2) :=
    moments P p r u G hp hr hu hli hG hLaw
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let I := {q : Fin m × Fin m // q.1 < q.2}
  letI : Nonempty I := ⟨⟨(⟨0, hm⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩⟩
  let A : Fin m → Support r → ℝ := fun j g => |Inner.inner ℝ (u j) g|
  let B : I → Support r → ℝ := fun i g =>
    ‖(Submodule.span ℝ {u i.val.1, u i.val.2}).starProjection g‖
  change Integrable (fun ω => R (G ω) ^ (2 : ℕ)) P ∧ _ at hMom
  have hA (j : Fin m) (g : Support r) : 1 + A j g ≤ R g :=
    add_le_add_right ((Finite.le_ciSup (fun i => A i g) j).trans (le_max_left _ _)) 1
  have hR (g : Support r) : 1 ≤ R g := by
    have h := hA ⟨0, hm⟩ g
    dsimp [A] at h
    linarith only [h, abs_nonneg (Inner.inner ℝ (u ⟨0, hm⟩) g)]
  have hB (g : Support r) (j l : Fin m) (hjl : j < l) :
      ‖(Submodule.span ℝ (u '' (↑({j, l} : Finset (Fin m)) : Set (Fin m)))).starProjection g‖ ≤ R g := by
    have h := (Finite.le_ciSup (fun i : I => B i g) ⟨(j, l), hjl⟩).trans
      (le_max_right (⨆ i, A i g) _)
    change B ⟨(j, l), hjl⟩ g ≤ _ at h
    simpa [B, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      using h.trans (show max (⨆ i, A i g) (⨆ i, B i g) ≤ R g by change _ ≤ 1 + _; linarith only)
  have hLip : LipschitzWith 1 R := by
    have hOne (x y : Support r) : R x - R y ≤ ‖x - y‖ := by
      change (1 + max (⨆ j, A j x) (⨆ i, B i x)) -
        (1 + max (⨆ j, A j y) (⨆ i, B i y)) ≤ _
      suffices hh : max (⨆ j, A j x) (⨆ i, B i x) ≤
          max (⨆ j, A j y) (⨆ i, B i y) + ‖x - y‖ by linarith only [hh]
      apply max_le
      · apply ciSup_le
        intro j
        have hdiff : A j x - A j y ≤ ‖x - y‖ := by
          calc
            _ ≤ |A j x - A j y| := le_abs_self _
            _ ≤ |Inner.inner ℝ (u j) (x - y)| := by
              rw [inner_sub_right]
              exact abs_abs_sub_abs_le_abs_sub _ _
            _ ≤ _ := by simpa [hu j] using norm_inner_le_norm (𝕜 := ℝ) (u j) (x - y)
        have hy := (Finite.le_ciSup (fun j => A j y) j).trans (le_max_left _ (⨆ i, B i y))
        linarith only [hdiff, hy]
      · apply ciSup_le
        intro i
        let Q := Submodule.span ℝ {u i.val.1, u i.val.2}
        have hdiff : B i x - B i y ≤ ‖x - y‖ := by
          calc
            _ ≤ |B i x - B i y| := le_abs_self _
            _ ≤ ‖Q.starProjection x - Q.starProjection y‖ := abs_norm_sub_norm_le _ _
            _ ≤ _ := by rw [← map_sub]; exact Q.norm_starProjection_apply_le _
        have hy := (Finite.le_ciSup (fun i => B i y) i).trans (le_max_right (⨆ j, A j y) _)
        linarith only [hdiff, hy]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, dist_eq_norm]
    simp only [NNReal.coe_one, one_mul]
    apply abs_le.mpr
    constructor
    · have h := hOne y x
      rw [norm_sub_rev] at h
      linarith only [h]
    · exact hOne x y
  change (∀ (j : Fin m) (g : Support r), 1 + |Inner.inner ℝ (u j) g| ≤ R g) at hA
  clear A B
  clear_value R
  let b : Support r → Fin m → ℝ := fun v j => (a j - Inner.inner ℝ (u j) v) / sigma
  change (∫ ω, |traceDerivative P G u (b (V0 ω))| ∂P) ≤
    c⁻¹ * C0 * M * kappa * (sigma * L + delta * L ^ ((3 : ℝ) / 2))
  let μ := standardLaw r
  let w : Support r → ℝ := fun g => R g ^ (3 : ℕ)
  have hRc : Continuous R := hLip.continuous
  have hwc : Continuous w := hRc.pow _
  have hw (g : Support r) : 0 ≤ w g := pow_nonneg (by linarith only [hR g]) _
  have hwi : Integrable w μ := by
    have hi : Integrable w (Measure.map G P) :=
      (integrable_map_measure (g := w) hwc.measurable.aestronglyMeasurable hG.aemeasurable).2 hMom.2.1
    change Integrable w (standardLaw r)
    exact hLaw ▸ hi
  let F : (Fin m → ℝ) → ℝ := fun d => μ.real (region u d 0)
  let F1 : Fin m → (Fin m → ℝ) → ℝ := fun j d =>
    deriv (fun t : ℝ => F (Function.update d j t)) (d j)
  let F2 : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun j l d =>
    deriv (fun t : ℝ => F1 j (Function.update d l t)) (d l)
  let ρ : Fin m → Fin m → ℝ := fun j l => Inner.inner ℝ (u j) (u l)
  have hρ (j l : Fin m) : 0 ≤ 1 - ρ j l := by
    apply sub_nonneg.mpr
    refine (le_abs_self _).trans ?_
    simpa [ρ, hu j, hu l] using norm_inner_le_norm (𝕜 := ℝ) (u j) (u l)
  have hRegular : (∀ j, Continuous (F1 j) ∧ ∀ d, 0 ≤ F1 j d) ∧
      (∀ j l, j < l → Continuous (F2 j l) ∧ ∀ d, 0 ≤ F2 j l d) := by
    have h := gaussian_boundary_regular_positive_ba801c43 m r hm hr u hu hli
    exact ⟨fun j => (h.1 j).2, fun j l hjl => (h.2 j l hjl).2⟩
  have hExpand (d : Fin m → ℝ) : traceDerivative P G u d =
      (∑ j : Fin m, (d j ^ 2 - 1) * F1 j d) -
      (∑ j : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => j < l),
        (1 - ρ j l) * (d j + d l) * F2 j l d) := by
    exact gaussian_trace_expansion_8768ba6c P m r hm hr u hu hli G hG hLaw d
  have hAbs (d : Fin m → ℝ) : |traceDerivative P G u d| ≤
      (∑ j : Fin m, (1 + d j ^ 2) * F1 j d) +
      (∑ j : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => j < l),
        (1 - ρ j l) * |d j + d l| * F2 j l d) := by
    rw [hExpand]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hj : 0 ≤ F1 j d := (hRegular.1 j).2 d
      rw [abs_mul, abs_of_nonneg hj]
      apply mul_le_mul_of_nonneg_right _ hj
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (d j)], by linarith only⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      have hn2 : 0 ≤ F2 j l d := (hRegular.2 j l hjl).2 d
      rw [abs_mul, abs_mul, abs_of_nonneg (hρ j l), abs_of_nonneg hn2]
  let U : (Fin m → ℝ) → Set (Support r) := fun d =>
    {g | g ∈ region u d (1 / R g) \ region u d 0}
  have hInner (j : Fin m) : Continuous (fun g : Support r => Inner.inner ℝ (u j) g) :=
    continuous_const.inner continuous_id
  have hInv : Continuous (fun g : Support r => 1 / R g) :=
    continuous_const.div hRc (fun g => by linarith only [hR g])
  have hU (d : Fin m → ℝ) : MeasurableSet (U d) := by
    have hShell : ∀ (R' : Support r → ℝ), Continuous R' → (∀ g, 1 ≤ R' g) →
        MeasurableSet {g : Support r | g ∈ region u d (1 / R' g) \ region u d 0} := by
      intro R' hRc' hR'
      have hInv' : Continuous (fun g : Support r => 1 / R' g) :=
        continuous_const.div hRc' (fun g => by linarith only [hR' g])
      have htop : IsClosed {g : Support r | ∀ j : Fin m, Inner.inner ℝ (u j) g ≤ d j + 1 / R' g} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun j =>
          isClosed_le (hInner j) (continuous_const.add hInv')
      have hbot : IsClosed (region u d 0) := by
        simpa only [region, Set.setOf_forall] using isClosed_iInter fun j =>
          isClosed_le (hInner j) continuous_const
      exact htop.measurableSet.diff hbot.measurableSet
    exact hShell R hRc hR
  let E1 (d : Fin m → ℝ) (j : Fin m) : Set (Support r) :=
    {g | ∃ (x : Support r) (t : ℝ), Inner.inner ℝ (u j) x = d j ∧
      (∀ a : Fin m, a ≠ j → Inner.inner ℝ (u a) x < d a) ∧
      0 < t ∧ t < 1 / (4 * R x) ∧ g = x + t • u j}
  let E2 (d : Fin m → ℝ) (j l : Fin m) : Set (Support r) :=
    {g | ∃ (x y : Support r) (s t : ℝ), g = x + y ∧
      Inner.inner ℝ (u j) x = d j ∧ Inner.inner ℝ (u l) x = d l ∧
      (∀ a : Fin m, a ∉ ({j, l} : Finset (Fin m)) → Inner.inner ℝ (u a) x < d a) ∧
      y = s • u j + t • u l ∧ 0 < s ∧ 0 < t ∧ 0 < ‖y‖ ∧ ‖y‖ < 1 / (4 * R x)}
  let T (d : Fin m → ℝ) (J : Finset (Fin m)) : Set (Support r) :=
    {g | ∃ (x y : Support r) (t : Fin m → ℝ), g = x + y ∧
      (∀ j : Fin m, j ∈ J → Inner.inner ℝ (u j) x = d j) ∧
      (∀ j : Fin m, j ∉ J → Inner.inner ℝ (u j) x < d j) ∧
      y = (∑ j ∈ J, t j • u j) ∧ (∀ j : Fin m, j ∈ J → 0 < t j) ∧
      0 < ‖y‖ ∧ ‖y‖ < 1 / (4 * R x)}
  let labels : Set (Finset (Fin m)) := {J | J.card = 1 ∨ J.card = 2}
  have hGeom (d : Fin m → ℝ) :
      labels.Pairwise (fun J K => Disjoint (T d J) (T d K)) ∧
        (⋃ J ∈ labels, T d J) ⊆ U d :=
    outward_regions_disjoint_shell_bfc4e175 m r hm hr u hu R hLip hR d
  have hT1 (d : Fin m → ℝ) (j : Fin m) : E1 d j ⊆ T d {j} := by
    intro g hg
    rcases hg with ⟨x, t, hEq, hlt, ht, hsmall, hsum⟩
    have hnorm : ‖t • u j‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    exact ⟨x, t • u j, fun _ => t, hsum,
      by simpa using hEq, by simpa using hlt, by simp, fun _ _ => ht,
      by rwa [hnorm], by rwa [hnorm]⟩
  have hT2 (d : Fin m → ℝ) (j l : Fin m) (hjl : j < l) : E2 d j l ⊆ T d {j, l} := by
    intro g hg
    rcases hg with ⟨x, y, s, t, hg, hj, hl, hlt, hy, hs', ht', hnorm, hsmall⟩
    refine ⟨x, y, fun k => if k = j then s else t, hg, ?_, hlt, ?_, ?_, hnorm, hsmall⟩
    · intro k hk'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
      rcases hk' with rfl | rfl
      · exact hj
      · exact hl
    · simpa [hjl.ne, Ne.symm hjl.ne] using hy
    · intro k hk'
      change 0 < (if k = j then s else t)
      split
      · exact hs'
      · exact ht'
  have hLab1 (j : Fin m) : ({j} : Finset (Fin m)) ∈ labels := by simp [labels]
  have hLab2 (j l : Fin m) (hjl : j < l) : ({j, l} : Finset (Fin m)) ∈ labels := by
    simp [labels, hjl.ne]
  have hFacet (d : Fin m → ℝ) (j : Fin m) :
      MeasurableSet (E1 d j) ∧
        c1 * (1 + d j ^ 2) * F1 j d ≤ ∫ g, (E1 d j).indicator w g ∂μ := by
    exact facet m r hm hr u hu hli R hLip hA d j
  have hSector (d : Fin m → ℝ) (j l : Fin m) (hjl : j < l) :
      MeasurableSet (E2 d j l) ∧
        c2 * (1 - ρ j l) * |d j + d l| * F2 j l d ≤ ∫ g, (E2 d j l).indicator w g ∂μ := by
    exact sector m r hm2 hr u hu hli R hLip hR hB d j l hjl
  clear hA hB hLip
  clear_value F1 F2
  clear F
  let Q : Finset ((j : Fin m) × Fin m) :=
    Finset.univ.sigma (fun j => Finset.univ.filter (fun l => j < l))
  let K := Fin m ⊕ ((j : Fin m) × Fin m)
  let D : Finset K := Finset.univ.disjSum Q
  let key : K → Finset (Fin m) := Sum.elim (fun j => {j}) (fun q => {q.1, q.2})
  let Z (d : Fin m → ℝ) : K → Set (Support r) :=
    Sum.elim (E1 d) (fun q => E2 d q.1 q.2)
  have hQ (q : (j : Fin m) × Fin m) (hq : q ∈ Q) : q.1 < q.2 :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
  have hKey : Set.InjOn key (D : Set K) := by
    intro i hi k hk' hEq
    cases i with
    | inl j =>
      cases k with
      | inl k =>
        have h : j = k := by simpa [key] using hEq
        rw [h]
      | inr q =>
        have hq := hQ q (Finset.inr_mem_disjSum.mp hk')
        have h := congrArg Finset.card hEq
        simp [key, hq.ne] at h
    | inr q =>
      have hq := hQ q (Finset.inr_mem_disjSum.mp hi)
      cases k with
      | inl j =>
        have h := congrArg Finset.card hEq
        simp [key, hq.ne] at h
      | inr s =>
        have hs' := hQ s (Finset.inr_mem_disjSum.mp hk')
        change ({q.1, q.2} : Finset (Fin m)) = {s.1, s.2} at hEq
        have h1 : q.1 = s.1 ∨ q.1 = s.2 := by
          have hmem : q.1 ∈ ({s.1, s.2} : Finset (Fin m)) := hEq ▸ (by simp)
          simpa using hmem
        have h2 : q.2 = s.1 ∨ q.2 = s.2 := by
          have hmem : q.2 ∈ ({s.1, s.2} : Finset (Fin m)) := hEq ▸ (by simp)
          simpa using hmem
        have e1 : q.1 = s.1 := by
          rcases h1 with h | h
          · exact h
          · rcases h2 with h' | h' <;> omega
        have e2 : q.2 = s.2 := by rcases h2 with h | h <;> omega
        cases q with
        | mk j l =>
          cases s with
          | mk j' l' =>
            change j = j' at e1
            change l = l' at e2
            subst j'
            subst l'
            rfl
  have hZD (d : Fin m → ℝ) (i : K) (hi : i ∈ D) :
      key i ∈ labels ∧ Z d i ⊆ T d (key i) ∧ MeasurableSet (Z d i) := by
    cases i with
    | inl j => exact ⟨hLab1 j, hT1 d j, (hFacet d j).1⟩
    | inr q =>
      have hq := hQ q (Finset.inr_mem_disjSum.mp hi)
      exact ⟨hLab2 q.1 q.2 hq, hT2 d q.1 q.2 hq, (hSector d q.1 q.2 hq).1⟩
  have hZS (d : Fin m → ℝ) (i : K) (hi : i ∈ D) : Z d i ⊆ U d := by
    intro g hg
    obtain ⟨hl, ht, _⟩ := hZD d i hi
    apply (hGeom d).2
    exact Set.mem_iUnion.mpr ⟨key i, Set.mem_iUnion.mpr ⟨hl, ht hg⟩⟩
  have hSum (d : Fin m → ℝ) (g : Support r) :
      (∑ i ∈ D, (Z d i).indicator w g) ≤ (U d).indicator w g := by
    classical
    by_cases h : ∃ i ∈ D, g ∈ Z d i
    · obtain ⟨i, hi, hg⟩ := h
      have hg' := hZS d i hi hg
      have heq : (∑ k ∈ D, (Z d k).indicator w g) = (Z d i).indicator w g := by
        apply Finset.sum_eq_single i
        · intro k hkd hki
          have hk0 : g ∉ Z d k := by
            intro hkg
            have hkdat := hZD d k hkd
            have hidat := hZD d i hi
            have hneq : key k ≠ key i := fun e => hki (hKey hkd hi e)
            exact (Set.disjoint_left.mp ((hGeom d).1 hkdat.1 hidat.1 hneq))
              (hkdat.2.1 hkg) (hidat.2.1 hg)
          simp [Set.indicator, hk0]
        · exact fun hni => (hni hi).elim
      rw [heq]
      simp [Set.indicator, hg, hg']
    · have heq : (∑ i ∈ D, (Z d i).indicator w g) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hgi : g ∉ Z d i := fun hg => h ⟨i, hi, hg⟩
        simp [Set.indicator, hgi]
      rw [heq]
      by_cases hg : g ∈ U d <;> simp [Set.indicator, hg, hw g]
  have hPoint (d : Fin m → ℝ) :
      |traceDerivative P G u d| ≤ c⁻¹ * ∫ g, (U d).indicator w g ∂μ := by
    have hZi (i : K) (hi : i ∈ D) : Integrable ((Z d i).indicator w) μ :=
      hwi.indicator (hZD d i hi).2.2
    have hInt : (∑ i ∈ D, ∫ g, (Z d i).indicator w g ∂μ) ≤
        ∫ g, (U d).indicator w g ∂μ := by
      rw [← integral_finset_sum D hZi]
      exact integral_mono (integrable_finset_sum D hZi) (hwi.indicator (hU d)) (hSum d)
    have hInt' : (∑ j : Fin m, ∫ g, (E1 d j).indicator w g ∂μ) +
        (∑ j : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => j < l),
          ∫ g, (E2 d j l).indicator w g ∂μ) ≤ ∫ g, (U d).indicator w g ∂μ := by
      let v : K → ℝ := Sum.elim (fun j => ∫ g, (E1 d j).indicator w g ∂μ)
        (fun q => ∫ g, (E2 d q.1 q.2).indicator w g ∂μ)
      have hv (i : K) : (∫ g, (Z d i).indicator w g ∂μ) = v i := by
        cases i <;> rfl
      simp only [hv] at hInt
      dsimp only [D, v] at hInt
      rw [Finset.sum_sumElim] at hInt
      rw [Finset.sum_sigma']
      exact hInt
    have hCmp1 (j : Fin m) :
        c * ((1 + d j ^ 2) * F1 j d) ≤ ∫ g, (E1 d j).indicator w g ∂μ := by
      have hn1 : 0 ≤ (1 + d j ^ 2) * F1 j d :=
        mul_nonneg (by positivity) ((hRegular.1 j).2 d)
      exact (mul_le_mul_of_nonneg_right (min_le_left c1 c2) hn1).trans
        (by simpa only [mul_assoc] using (hFacet d j).2)
    have hCmp2 (j l : Fin m) (hjl : j < l) :
        c * ((1 - ρ j l) * |d j + d l| * F2 j l d) ≤ ∫ g, (E2 d j l).indicator w g ∂μ := by
      have hn2 : 0 ≤ (1 - ρ j l) * |d j + d l| * F2 j l d :=
        mul_nonneg (mul_nonneg (hρ j l) (abs_nonneg _)) ((hRegular.2 j l hjl).2 d)
      exact (mul_le_mul_of_nonneg_right (min_le_right c1 c2) hn2).trans
        (by simpa only [mul_assoc] using (hSector d j l hjl).2)
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm _ c]
    refine (mul_le_mul_of_nonneg_left (hAbs d) hc.le).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine (add_le_add (Finset.sum_le_sum (fun j _ => hCmp1 j)) ?_).trans hInt'
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l hl => hCmp2 j l (Finset.mem_filter.mp hl).2)
  clear hSum hKey hZS hZD hQ hGeom hT1 hT2 hLab1 hLab2 hFacet hSector hAbs
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (standardLaw r)
    rw [← hLaw]
    exact Measure.isProbabilityMeasure_map hG.aemeasurable
  have hbc (j : Fin m) : Continuous (fun v : Support r => b v j) :=
    (continuous_const.sub (hInner j)).div continuous_const (fun _ => hs.ne')
  let q : Support r → ℝ := fun g => 1 / R g
  have hq (g : Support r) : q g = 1 / R g := rfl
  change Continuous q at hInv
  clear_value q
  let top (t : Support r → ℝ) : Set (Support r × Support r) :=
    {z | ∀ j : Fin m, Inner.inner ℝ (u j) z.2 ≤ b z.1 j + t z.2}
  have htop (t : Support r → ℝ) (ht : Continuous t) : IsClosed (top t) := by
    change IsClosed {z : Support r × Support r | ∀ j : Fin m,
      Inner.inner ℝ (u j) z.2 ≤ b z.1 j + t z.2}
    simpa only [Set.setOf_forall] using isClosed_iInter (fun j : Fin m =>
      isClosed_le ((hInner j).comp continuous_snd)
        (((hbc j).comp continuous_fst).add (ht.comp continuous_snd)))
  let pair : Ω × Support r → Support r × Support r := fun z => (V0 z.1, z.2)
  have hp1 : Measurable (fun z : Ω × Support r => V0 z.1) := hV.comp measurable_fst
  have hp2 : Measurable (fun z : Ω × Support r => z.2) := measurable_snd
  have hpair : Measurable pair := hp1.prodMk hp2
  let s₁ := top q
  let s₀ := top (fun _ => 0)
  have hs₁ : IsClosed s₁ := htop q hInv
  have hs₀ : IsClosed s₀ := htop (fun _ => 0) continuous_const
  let S : Set (Ω × Support r) := pair ⁻¹' (s₁ \ s₀)
  have hS (ω : Ω) (g : Support r) : (ω, g) ∈ S ↔ g ∈ U (b (V0 ω)) := by
    change ((∀ j : Fin m, Inner.inner ℝ (u j) g ≤ b (V0 ω) j + q g) ∧
      ¬ (∀ j : Fin m, Inner.inner ℝ (u j) g ≤ b (V0 ω) j + 0)) ↔ _
    rw [hq]
    rfl
  have hS_raw (ω : Ω) (g : Support r) (hω : (ω, g) ∈ S) :
      g ∈ region u (b (V0 ω)) (1 / R g) \ region u (b (V0 ω)) 0 := by
    have hmem : (∀ j : Fin m, Inner.inner ℝ (u j) g ≤ b (V0 ω) j + q g) ∧
        ¬ (∀ j : Fin m, Inner.inner ℝ (u j) g ≤ b (V0 ω) j + 0) := hω
    refine ⟨fun j => ?_, hmem.2⟩
    simpa only [hq] using hmem.1 j
  clear_value s₁ s₀ pair
  have hSm : MeasurableSet S := by
    change MeasurableSet (pair ⁻¹' (s₁ \ s₀))
    as_aux_lemma =>
      have hm₁ : MeasurableSet s₁ := hs₁.measurableSet
      have hm₀ : MeasurableSet s₀ := hs₀.measurableSet
      exact (hm₁.diff hm₀).preimage hpair
  let f : Ω × Support r → ℝ := S.indicator (fun z => w z.2)
  have hfi : Integrable f (P.prod μ) := (hwi.comp_snd P).indicator hSm
  have hSlice (ω : Ω) (g : Support r) : f (ω, g) = (U (b (V0 ω))).indicator w g := by
    classical
    by_cases hg : g ∈ U (b (V0 ω)) <;> simp [f, Set.indicator, hS, hg]
  have hStart : (∫ ω, |traceDerivative P G u (b (V0 ω))| ∂P) ≤
      c⁻¹ * ∫ g, (∫ ω, f (ω, g) ∂P) ∂μ := by
    have hleft : Integrable (fun ω => c⁻¹ * ∫ g, f (ω, g) ∂μ) P :=
      hfi.integral_prod_left.const_mul _
    calc
      _ ≤ ∫ ω, c⁻¹ * ∫ g, f (ω, g) ∂μ ∂P := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hleft
        exact Filter.Eventually.of_forall fun ω => by simpa only [hSlice] using hPoint (b (V0 ω))
      _ = _ := by rw [integral_const_mul, ← integral_prod f hfi, integral_prod_symm f hfi]
  have hPos (g : Support r) : 0 < R g := lt_of_lt_of_le zero_lt_one (hR g)
  have hCond (g : Support r) : (∫ ω, f (ω, g) ∂P) ≤
      C0 * kappa * (sigma * R g ^ (2 : ℕ) + delta * w g) := by
    let Dg : Set Ω := (fun ω => (ω, g)) ⁻¹' S
    have hDgm : MeasurableSet Dg := hSm.preimage measurable_prodMk_right
    let ag : Fin m → ℝ := fun j => a j - sigma * Inner.inner ℝ (u j) g
    let sg : ℝ := sigma / R g
    have hsg : 0 < sg := div_pos hs (hPos g)
    have hshift (v : Support r) (t : ℝ) (j : Fin m) :
        Inner.inner ℝ (u j) g ≤ b v j + t ↔
        Inner.inner ℝ (u j) v ≤ ag j + sigma * t := by
      change _ ≤ (a j - Inner.inner ℝ (u j) v) / sigma + t ↔ _
      rw [← sub_le_iff_le_add, le_div_iff₀ hs]
      dsimp only [ag]
      constructor <;> intro hh <;> linarith only [hh]
    have hsub : Dg ⊆ V0 ⁻¹' (region u ag sg \ region u ag (-sg)) := by
      intro ω hω
      have hmem := hS_raw ω g hω
      refine ⟨?_, ?_⟩
      · intro j
        have hj := (hshift (V0 ω) (1 / R g) j).1 (hmem.1 j)
        simpa only [sg, div_eq_mul_inv, one_mul] using hj
      · intro hbad
        apply hmem.2
        intro j
        apply (hshift (V0 ω) 0 j).2
        have hj : Inner.inner ℝ (u j) (V0 ω) ≤ ag j + -sg := hbad j
        linarith only [hj, hsg]
    have hprob : P.real Dg ≤ C0 * kappa * (sg + delta) :=
      (measureReal_mono hsub).trans (hshell ag sg hsg)
    have hfEq : (fun ω => f (ω, g)) = Dg.indicator (fun _ => w g) := by
      classical
      funext ω
      by_cases h : ω ∈ Dg
      · have h' : (ω, g) ∈ S := h
        simp [f, Set.indicator, h, h']
      · have h' : (ω, g) ∉ S := h
        simp [f, Set.indicator, h, h']
    rw [hfEq, integral_indicator_const _ hDgm]
    change P.real Dg * w g ≤ _
    refine (mul_le_mul_of_nonneg_right hprob (hw g)).trans (le_of_eq ?_)
    change C0 * kappa * (sigma / R g + delta) * R g ^ (3 : ℕ) =
      C0 * kappa * (sigma * R g ^ (2 : ℕ) + delta * R g ^ (3 : ℕ))
    field_simp [(hPos g).ne']
  let w2 : Support r → ℝ := fun g => R g ^ (2 : ℕ)
  have hw2c : Continuous w2 := hRc.pow _
  have hw2i : Integrable w2 μ := by
    change Integrable w2 (standardLaw r)
    rw [← hLaw]
    exact (integrable_map_measure (g := w2) hw2c.measurable.aestronglyMeasurable hG.aemeasurable).2 hMom.1
  have hEnd : (∫ g, (∫ ω, f (ω, g) ∂P) ∂μ) ≤
      C0 * kappa * (sigma * (M * L) + delta * (M * L ^ ((3 : ℝ) / 2))) := by
    have hi2 := hw2i.const_mul sigma
    have hi3 := hwi.const_mul delta
    have hbound : Integrable (fun g => C0 * kappa * (sigma * w2 g + delta * w g)) μ :=
      (hi2.add hi3).const_mul _
    refine (integral_mono hfi.integral_prod_right hbound hCond).trans ?_
    rw [integral_const_mul, integral_add hi2 hi3, integral_const_mul, integral_const_mul]
    have hmap2 : (∫ g, w2 g ∂μ) = ∫ ω, w2 (G ω) ∂P := by
      change (∫ g, w2 g ∂standardLaw r) = _
      rw [← hLaw]
      exact integral_map hG.aemeasurable hw2c.measurable.aestronglyMeasurable
    have hmap3 : (∫ g, w g ∂μ) = ∫ ω, w (G ω) ∂P := by
      change (∫ g, w g ∂standardLaw r) = _
      rw [← hLaw]
      exact integral_map hG.aemeasurable hwc.measurable.aestronglyMeasurable
    rw [hmap2, hmap3]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC0.le (by linarith only [hk]))
    exact add_le_add (mul_le_mul_of_nonneg_left hMom.2.2.1 hs.le)
      (mul_le_mul_of_nonneg_left hMom.2.2.2 hd)
  refine hStart.trans ((mul_le_mul_of_nonneg_left hEnd (inv_nonneg.mpr hc.le)).trans (le_of_eq ?_))
  ring
  /- @proof-region region.root.454ab4fa619e end -/

end

end Statlib.Imported

