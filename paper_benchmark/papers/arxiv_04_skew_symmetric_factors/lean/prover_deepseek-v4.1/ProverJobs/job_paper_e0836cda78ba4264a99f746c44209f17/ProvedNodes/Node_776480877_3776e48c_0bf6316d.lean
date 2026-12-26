import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem exterior_resolvent_cauchy_bound_3776e48c : ∀ (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ)
    (x : ℂ) (hx : (8 : ℝ) < ‖x‖)
    (hA : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ →
      Matrix.det (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ≠ 0),
    ‖conjInner w
        (((A - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)
        - ((n : ℂ)⁻¹ *
            Matrix.trace ((A - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))
          * conjInner w v‖
      ≤ (3 : ℝ) *
        ⨆ (z : {z : ℂ // ‖z‖ = (6 : ℝ)}),
          ‖conjInner w
              (((A - z.1 • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)
              - ((n : ℂ)⁻¹ *
                  Matrix.trace ((A - z.1 • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))
                * conjInner w v‖ := by
  /- @proof-region region.target-node.session.3ce1141939d827f2 begin -/
  intro n hn A v w x hx hA
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  let F : ℂ → ℂ := fun z =>
    conjInner w
        (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)
      - ((n : ℂ)⁻¹ *
          Matrix.trace ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))
        * conjInner w v
  have hdetDiff : ∀ (M : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j : Fin n, Differentiable ℂ (fun z => M z i j)) →
      Differentiable ℂ (fun z => (M z).det) := by
    intro M hM
    have hsum : Differentiable ℂ
        (∑ σ : Equiv.Perm (Fin n),
          fun z : ℂ => Equiv.Perm.sign σ • ∏ i : Fin n, M z (σ i) i) := by
      apply Differentiable.sum
      intro σ _
      apply Differentiable.const_smul
      have hprod : Differentiable ℂ
          (∏ i : Fin n, fun z : ℂ => M z (σ i) i) := by
        apply Differentiable.finset_prod
        intro i _
        exact hM (σ i) i
      convert hprod using 1
      funext z
      simp only [Finset.prod_apply]
    convert hsum using 1
    funext z
    simpa only [Finset.sum_apply] using Matrix.det_apply (M z)
  have hMdiff : ∀ i j : Fin n, Differentiable ℂ
      (fun z : ℂ => (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j) := by
    intro i j
    have hbase : Differentiable ℂ
        (fun z : ℂ => A i j - z * (1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
      (differentiable_const (A i j)).sub
        ((differentiable_id (𝕜 := ℂ)).mul
          (differentiable_const ((1 : Matrix (Fin n) (Fin n) ℂ) i j)))
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hbase
  have hdet0 : Differentiable ℂ
      (fun z : ℂ => (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :=
    hdetDiff _ hMdiff
  have hAdjDiff : ∀ i j : Fin n, Differentiable ℂ
      (fun z : ℂ => (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate i j) := by
    intro i j
    have hNdiff : ∀ k l : Fin n, Differentiable ℂ
        (fun z : ℂ =>
          (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).updateRow j
            (Pi.single i (1 : ℂ))) k l)) := by
      intro k l
      by_cases hk : k = j
      · have hconst : (fun z : ℂ =>
            (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).updateRow j
              (Pi.single i (1 : ℂ))) k l)) =
            fun _ : ℂ => ((Pi.single i (1 : ℂ) : Fin n → ℂ) l) := by
          funext z
          rw [hk]
          simp [Matrix.updateRow]
        rw [hconst]
        exact differentiable_const _
      · have hEq : (fun z : ℂ =>
            (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).updateRow j
              (Pi.single i (1 : ℂ))) k l)) =
            fun z : ℂ => (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) k l := by
          funext z
          simp [Matrix.updateRow, hk]
        rw [hEq]
        exact hMdiff k l
    have hdetN := hdetDiff
      (fun z : ℂ =>
        ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).updateRow j
          (Pi.single i (1 : ℂ)))) hNdiff
    simpa only [Matrix.adjugate_apply] using hdetN
  have hInvEntry : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ → ∀ i j : Fin n,
      DifferentiableAt ℂ
        (fun t : ℂ => ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) i j) z := by
    intro z hz i j
    have hdetAt : DifferentiableAt ℂ
        (fun t : ℂ => (A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z :=
      hdet0.differentiableAt
    have hunit : IsUnit ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :=
      isUnit_iff_ne_zero.mpr (hA z hz)
    have hrinv : DifferentiableAt ℂ
        (fun t : ℂ => Ring.inverse
          ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).det)) z := by
      have h := (differentiableAt_inverse hunit).comp z hdetAt
      simpa only [Function.comp_def] using h
    have hadjAt : DifferentiableAt ℂ
        (fun t : ℂ => (A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate i j) z :=
      (hAdjDiff i j).differentiableAt
    have hprod := hrinv.mul hadjAt
    simpa only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul] using hprod
  have hmulVecDiff : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ → ∀ i : Fin n,
      DifferentiableAt ℂ
        (fun t : ℂ =>
          (((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v) i) z := by
    intro z hz i
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℂ
          (fun t : ℂ =>
            ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) i j * v j) z := by
      intro j _
      exact (hInvEntry z hz i j).mul (differentiableAt_const (v j))
    have hsum := DifferentiableAt.sum (u := (Finset.univ : Finset (Fin n))) hterm
    convert hsum using 1
    funext t
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct]
  have hInnerDiff : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ →
      DifferentiableAt ℂ
        (fun t : ℂ =>
          conjInner w
            (((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)) z := by
    intro z hz
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℂ
          (fun t : ℂ =>
            star (w i) *
              (((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v) i) z := by
      intro i _
      exact (differentiableAt_const (star (w i))).mul (hmulVecDiff z hz i)
    have hsum := DifferentiableAt.sum (u := (Finset.univ : Finset (Fin n))) hterm
    convert hsum using 1
    funext t
    simp only [Finset.sum_apply, conjInner]
  have hTraceDiff : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ →
      DifferentiableAt ℂ
        (fun t : ℂ =>
          Matrix.trace ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) z := by
    intro z hz
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℂ
          (fun t : ℂ =>
            ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) i i) z := by
      intro i _
      exact hInvEntry z hz i i
    have hsum := DifferentiableAt.sum (u := (Finset.univ : Finset (Fin n))) hterm
    convert hsum using 1
    funext t
    simp [Finset.sum_apply, Matrix.trace, Matrix.diag_apply]
  have hFdiff : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ → DifferentiableAt ℂ F z := by
    intro z hz
    have hFirst := hInnerDiff z hz
    have hTrace := hTraceDiff z hz
    have hSecond : DifferentiableAt ℂ
        (fun t : ℂ =>
          ((n : ℂ)⁻¹ *
              Matrix.trace ((A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))
            * conjInner w v) z :=
      ((differentiableAt_const ((n : ℂ)⁻¹)).mul hTrace).mul
        (differentiableAt_const (conjInner w v))
    dsimp only [F]
    exact hFirst.sub hSecond
  let H : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun u => ((1 : Matrix (Fin n) (Fin n) ℂ) - u • A)⁻¹
  have hMcont : Continuous (fun u : ℂ =>
      (1 : Matrix (Fin n) (Fin n) ℂ) - u • A) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    fun_prop
  have hScalarInvAt : ContinuousAt Ring.inverse
      ((1 : Matrix (Fin n) (Fin n) ℂ).det) := by
    have hdet1 : (1 : Matrix (Fin n) (Fin n) ℂ).det = (1 : ℂ) := by simp
    rw [hdet1]
    exact (differentiableAt_inverse (𝕜 := ℂ) (R := ℂ) (x := (1 : ℂ))
      (isUnit_iff_ne_zero.mpr one_ne_zero)).continuousAt
  have hHmat_cont : ContinuousAt H 0 := by
    have hmat : ContinuousAt Inv.inv
        (1 : Matrix (Fin n) (Fin n) ℂ) :=
      continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) ℂ) hScalarInvAt
    have hmat' : ContinuousAt Inv.inv
        ((1 : Matrix (Fin n) (Fin n) ℂ) - (0 : ℂ) • A) := by
      simpa using hmat
    have hcomp : ContinuousAt
        (Inv.inv ∘ fun u : ℂ =>
          (1 : Matrix (Fin n) (Fin n) ℂ) - u • A) 0 :=
      ContinuousAt.comp
        (f := fun u : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) - u • A)
        (x := (0 : ℂ)) (g := Inv.inv) hmat' hMcont.continuousAt
    simpa only [H, Function.comp_def] using hcomp
  have hcoord : ∀ i j : Fin n, Continuous
      (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) := by
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)
  have hHentry : ∀ i j : Fin n,
      Tendsto (fun u : ℂ => H u i j) (𝓝 0) (𝓝 (H 0 i j)) := by
    intro i j
    exact ((hcoord i j).continuousAt.comp hHmat_cont).tendsto
  let K : ℂ → ℂ := fun u =>
    conjInner w ((H u).mulVec v)
      - ((n : ℂ)⁻¹ * Matrix.trace (H u)) * conjInner w v
  have hScont : Continuous
      (fun M : Matrix (Fin n) (Fin n) ℂ =>
        conjInner w (M.mulVec v)
          - ((n : ℂ)⁻¹ * Matrix.trace M) * conjInner w v) := by
    simp only [conjInner, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag]
    continuity
  have hKcont : ContinuousAt K 0 := by
    have hcomp : ContinuousAt
        ((fun M : Matrix (Fin n) (Fin n) ℂ =>
            conjInner w (M.mulVec v)
              - ((n : ℂ)⁻¹ * Matrix.trace M) * conjInner w v) ∘ H) 0 :=
      ContinuousAt.comp (f := H) (x := (0 : ℂ))
        (g := fun M : Matrix (Fin n) (Fin n) ℂ =>
          conjInner w (M.mulVec v)
            - ((n : ℂ)⁻¹ * Matrix.trace M) * conjInner w v)
        hScont.continuousAt hHmat_cont
    simpa only [K, Function.comp_def] using hcomp
  have hK0 : K 0 = 0 := by
    simp [K, H, hnC, Matrix.mulVec, Matrix.trace, conjInner, dotProduct,
      Matrix.one_apply]
  have hKlim : Tendsto K (𝓝 0) (𝓝 0) := by
    simpa only [hK0] using hKcont.tendsto
  have hG_rel : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ → z ≠ 0 →
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
        = (-z⁻¹) • H (z⁻¹) := by
    intro z hz6 hz
    let M2 : Matrix (Fin n) (Fin n) ℂ :=
      (1 : Matrix (Fin n) (Fin n) ℂ) - z⁻¹ • A
    have hM2eq : M2 = (-z⁻¹) • (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      dsimp only [M2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hz]
      ring
    have hM2det : IsUnit M2.det := by
      rw [hM2eq, Matrix.det_smul]
      exact isUnit_iff_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hz)))
          (hA z hz6))
    have hM1eq : A - z • (1 : Matrix (Fin n) (Fin n) ℂ) = (-z) • M2 := by
      dsimp only [M2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hz]
      ring
    let k : ℂˣ := Units.mk0 (-z) (neg_ne_zero.mpr hz)
    have hinv := Matrix.inv_smul' M2 k hM2det
    have hkM : k • M2 = A - z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      change (-z) • M2 = A - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      exact hM1eq.symm
    have hk_inv : ((k⁻¹ : ℂˣ) : ℂ) = -z⁻¹ := by
      change ((-z)⁻¹ : ℂ) = -z⁻¹
      simp
    have hscalar : k⁻¹ • M2⁻¹ = (-z⁻¹) • M2⁻¹ := by
      ext i j
      change (((k⁻¹ : ℂˣ) : ℂ) * (M2⁻¹ i j)) =
        (-z⁻¹) * (M2⁻¹ i j)
      rw [hk_inv]
    rw [hkM, hscalar] at hinv
    simpa only [H, M2] using hinv
  have hInner_smul : ∀ (c : ℂ) (y : Fin n → ℂ),
      conjInner w (c • y) = c * conjInner w y := by
    intro c y
    simp only [conjInner, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hMulVec_smul : ∀ (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
      ((c • M).mulVec v) = c • (M.mulVec v) := by
    intro c M
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hTrace_smul : ∀ (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace (c • M) = c * Matrix.trace M := by
    intro c M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
  have hF_eq : ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ → z ≠ 0 →
      F z = (-z⁻¹) * K (z⁻¹) := by
    intro z hz6 hz
    have hG := hG_rel z hz6 hz
    dsimp only [F, K]
    rw [hG, hMulVec_smul, hInner_smul, hTrace_smul]
    ring
  have hinv_tendsto : Tendsto (fun z : ℂ => z⁻¹)
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun z : ℂ => ‖z‖)
        (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) Filter.atTop :=
      Filter.tendsto_comap
    have hreal := tendsto_inv_atTop_zero.comp hnorm
    simpa only [norm_inv] using hreal
  have hneg_tendsto : Tendsto (fun z : ℂ => -z⁻¹)
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) := by
    simpa using hinv_tendsto.neg
  have hKcomp : Tendsto (fun z : ℂ => K (z⁻¹))
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) :=
    hKlim.comp hinv_tendsto
  have hprod_tendsto : Tendsto (fun z : ℂ => (-z⁻¹) * K (z⁻¹))
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) := by
    simpa using hneg_tendsto.mul hKcomp
  have hnorm_ge6 : ∀ᶠ z : ℂ in
      Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop, (6 : ℝ) ≤ ‖z‖ := by
    have hge_real : ∀ᶠ r : ℝ in Filter.atTop, (6 : ℝ) ≤ r :=
      Filter.eventually_atTop.2 ⟨6, fun r hr => hr⟩
    exact Filter.tendsto_comap.eventually hge_real
  have hF_eq_ev : ∀ᶠ z : ℂ in
      Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop,
      (-z⁻¹) * K (z⁻¹) = F z := by
    filter_upwards [hnorm_ge6] with z hz6
    exact (hF_eq z hz6 (by
      intro hz
      subst z
      norm_num at hz6)).symm
  have hFlim : Tendsto F
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) :=
    Filter.Tendsto.congr' hF_eq_ev hprod_tendsto
  let B : ℝ := ⨆ (z : {z : ℂ // ‖z‖ = (6 : ℝ)}), ‖F z.1‖
  have hCircleSet : Metric.sphere (0 : ℂ) (6 : ℝ) =
      {z : ℂ | ‖z‖ = (6 : ℝ)} := by
    ext z
    simp [Metric.sphere, dist_eq_norm]
  have hCompactCircle : IsCompact {z : ℂ | ‖z‖ = (6 : ℝ)} := by
    rw [← hCircleSet]
    exact isCompact_sphere 0 6
  have hNormContOnCircle : ContinuousOn (fun z : ℂ => ‖F z‖)
      {z : ℂ | ‖z‖ = (6 : ℝ)} := by
    intro z hz
    have hzn : ‖z‖ = (6 : ℝ) := by simpa using hz
    exact ((hFdiff z (le_of_eq hzn.symm)).continuousAt.norm).continuousWithinAt
  have hCompactRange : IsCompact
      ((fun z : ℂ => ‖F z‖) '' {z : ℂ | ‖z‖ = (6 : ℝ)}) :=
    hCompactCircle.image_of_continuousOn hNormContOnCircle
  have hRangeEq : Set.range
        (fun z : {z : ℂ // ‖z‖ = (6 : ℝ)} => ‖F z.1‖) =
      (fun z : ℂ => ‖F z‖) '' {z : ℂ | ‖z‖ = (6 : ℝ)} := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hBdd : BddAbove (Set.range
      (fun z : {z : ℂ // ‖z‖ = (6 : ℝ)} => ‖F z.1‖)) := by
    rw [hRangeEq]
    exact hCompactRange.bddAbove
  have hBle : ∀ z : ℂ, ‖z‖ = (6 : ℝ) → ‖F z‖ ≤ B := by
    intro z hz
    dsimp only [B]
    exact le_ciSup hBdd ⟨z, hz⟩
  have hBnonneg : 0 ≤ B := by
    have hz6 : ‖(6 : ℂ)‖ = (6 : ℝ) := by norm_num
    exact le_trans (norm_nonneg (F (6 : ℂ))) (hBle (6 : ℂ) hz6)
  have hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      (6 : ℝ) < R ∧ ‖x‖ < R ∧ ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ ε := by
    intro ε hε
    have hev_dist : ∀ᶠ z : ℂ in
        Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop, dist (F z) 0 < ε :=
      (Metric.tendsto_nhds.mp hFlim) ε hε
    have hev : ∀ᶠ z : ℂ in
        Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop, ‖F z‖ < ε := by
      filter_upwards [hev_dist] with z hz
      simpa [dist_eq_norm] using hz
    have hmem : {z : ℂ | ‖F z‖ < ε} ∈
        Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop := hev
    rcases Filter.mem_comap.mp hmem with ⟨t, ht, htsub⟩
    have ht' : ∀ᶠ r : ℝ in Filter.atTop, r ∈ t := ht
    rcases Filter.eventually_atTop.mp ht' with ⟨R0, hR0⟩
    let R : ℝ := max (max R0 6) (‖x‖ + 1)
    have hR0R : R0 ≤ R :=
      le_trans (le_max_left R0 6) (le_max_left (max R0 6) (‖x‖ + 1))
    have hRe : ‖x‖ + 1 ≤ R := le_max_right (max R0 6) (‖x‖ + 1)
    have hR6 : (6 : ℝ) < R := by
      have hx8 : (8 : ℝ) < ‖x‖ := hx
      linarith
    have hxR : ‖x‖ < R := by linarith
    refine ⟨R, hR6, hxR, ?_⟩
    intro z hz
    have hz_mem : ‖z‖ ∈ t := hR0 ‖z‖ (by
      rw [hz]
      exact hR0R)
    have hzF : z ∈ {z : ℂ | ‖F z‖ < ε} := htsub hz_mem
    exact le_of_lt hzF
  have heps_bound : ∀ ε : ℝ, 0 < ε → ‖F x‖ ≤ max B ε := by
    intro ε hε
    rcases hfar ε hε with ⟨R, hR6, hxR, hout⟩
    let U : Set ℂ := {z : ℂ | (6 : ℝ) < ‖z‖ ∧ ‖z‖ < R}
    have hUopen : IsOpen U := by
      have h1 : IsOpen {z : ℂ | (6 : ℝ) < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have h2 : IsOpen {z : ℂ | ‖z‖ < R} :=
        isOpen_lt continuous_norm continuous_const
      simpa only [U, Set.setOf_and] using h1.inter h2
    have hUsubBall : U ⊆ Metric.ball (0 : ℂ) R := by
      intro z hz
      simpa [Metric.mem_ball, dist_eq_norm] using hz.2
    have hUBdd : Bornology.IsBounded U :=
      Bornology.IsBounded.subset
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)) hUsubBall
    have hcl_ge6 : closure U ⊆ {z : ℂ | (6 : ℝ) ≤ ‖z‖} :=
      closure_minimal (fun z hz => le_of_lt hz.1)
        (isClosed_le continuous_const continuous_norm)
    have hcl_leR : closure U ⊆ {z : ℂ | ‖z‖ ≤ R} :=
      closure_minimal (fun z hz => le_of_lt hz.2)
        (isClosed_le continuous_norm continuous_const)
    have hUdiff : DifferentiableOn ℂ F U := by
      intro z hz
      exact (hFdiff z (le_of_lt hz.1)).differentiableWithinAt
    have hUcontClosure : ContinuousOn F (closure U) := by
      intro z hz
      exact ((hFdiff z (hcl_ge6 hz)).continuousAt).continuousWithinAt
    have hDiffCont : DiffContOnCl ℂ F U := ⟨hUdiff, hUcontClosure⟩
    have hfrontSub : frontier U ⊆ {z : ℂ | ‖z‖ = (6 : ℝ) ∨ ‖z‖ = R} := by
      intro z hzfront
      have hzfront' := hzfront
      rw [hUopen.frontier_eq] at hzfront'
      obtain ⟨hzcl, hznotU⟩ := hzfront'
      have hz6le : (6 : ℝ) ≤ ‖z‖ := hcl_ge6 hzcl
      have hzRle : ‖z‖ ≤ R := hcl_leR hzcl
      have hnotboth : ¬ ((6 : ℝ) < ‖z‖ ∧ ‖z‖ < R) := by
        intro hlt
        exact hznotU hlt
      by_cases hz6 : ‖z‖ = (6 : ℝ)
      · exact Or.inl hz6
      · have h6lt : (6 : ℝ) < ‖z‖ :=
          lt_of_le_of_ne hz6le (Ne.symm hz6)
        have hnotRlt : ¬ ‖z‖ < R := by
          intro hRlt
          exact hnotboth ⟨h6lt, hRlt⟩
        exact Or.inr (le_antisymm hzRle (le_of_not_gt hnotRlt))
    have hFrontBound : ∀ z ∈ frontier U, ‖F z‖ ≤ max B ε := by
      intro z hzf
      rcases hfrontSub hzf with hz6 | hzR
      · exact le_trans (hBle z hz6) (le_max_left B ε)
      · exact le_trans (hout z hzR) (le_max_right B ε)
    have hxU : x ∈ U := by
      exact ⟨by linarith [hx], hxR⟩
    have hxcl : x ∈ closure U := subset_closure hxU
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      hUBdd hDiffCont hFrontBound hxcl
  have hExB : ‖F x‖ ≤ B := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hmax := heps_bound δ hδ
    have hle : max B δ ≤ B + δ :=
      max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left hBnonneg)
    exact le_trans hmax hle
  have hfinal : ‖F x‖ ≤ (3 : ℝ) * B := by
    exact le_trans hExB (by linarith [hBnonneg])
  simpa only [F, B] using hfinal
  /- @proof-region region.target-node.session.3ce1141939d827f2 end -/

end Statlib.Imported

