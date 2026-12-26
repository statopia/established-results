import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem common_compact_product_cutoff_approximants_568c3f54 : ∀ (d n : ℕ) (hn : 0 < n)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F)
    (G : ℕ → (Fin n → DataSpace d) → ℝ)
    (ε : ℕ → ℝ)
    (hεpos : ∀ k : ℕ, 0 < ε k)
    (hεtend : Tendsto ε atTop (𝓝 0))
    (hGval : ∀ (k : ℕ) (z : Fin n → DataSpace d), |G k z - F z| ≤ ε k)
    (hGderiv : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ ε k)
    (hGtensor : ∀ k : ℕ, ∃ (m : ℕ) (c : Fin m → ℝ)
      (f : Fin m → Fin n → DataSpace d → ℝ),
      (∀ (j : Fin m) (i : Fin n), SmoothCompactSupport (f j i)) ∧
      ∀ z : Fin n → DataSpace d,
        G k z = ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)),
    ∃ (K : Set (Fin n → DataSpace d))
      (G' : ℕ → (Fin n → DataSpace d) → ℝ)
      (η : ℕ → ℝ),
      IsCompact K ∧
      (∀ k : ℕ, 0 < η k) ∧
      Tendsto η atTop (𝓝 0) ∧
      (∀ k : ℕ, Function.support F ⊆ K ∧ Function.support (G' k) ⊆ K) ∧
      (∀ k : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G' k)) ∧
      (∀ k : ℕ, ∃ (m : ℕ) (c : Fin m → ℝ)
        (f : Fin m → Fin n → DataSpace d → ℝ),
        (∀ (j : Fin m) (i : Fin n), SmoothCompactSupport (f j i)) ∧
        ∀ z : Fin n → DataSpace d,
          G' k z = ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)) ∧
      (∀ (k : ℕ) (z : Fin n → DataSpace d), |G' k z - F z| ≤ η k) ∧
      (∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a -
         pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ η k) ∧
      (∀ k : ℕ, Measurable (G' k) ∧
        ∀ (i : Fin n) (a : Fin d),
          Measurable (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a) ∧
          ∀ z : Fin n → DataSpace d,
            HasDerivAt
              (fun s : ℝ =>
                G' k (Function.update z i (Function.update (z i) a s)))
              (pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a)
              (z i a)) := by
  /- @proof-region region.target-node.session.c5a08de29d71d753 begin -/
  classical
  intro d n hn F hF G ε hεpos hεtend hGval hGderiv hGtensor
  let K0 : Set (Fin n → DataSpace d) := tsupport F
  have hK0compact : IsCompact K0 := by
    simpa [K0] using hF.2
  have hK0bdd : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K0, ∀ i : Fin n, ‖z i‖ < R := by
    rcases hK0compact.isBounded.subset_closedBall (0 : Fin n → DataSpace d) with ⟨r, hr⟩
    refine ⟨max r 0 + 1, by linarith [le_max_right r 0], ?_⟩
    intro z hz i
    have hz_norm : ‖z‖ ≤ r := by
      simpa [Metric.mem_closedBall] using hr hz
    have hcoord : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    have hrle : r ≤ max r 0 := le_max_left r 0
    linarith
  rcases hK0bdd with ⟨R, hRpos, hR⟩
  let bump : ContDiffBump (0 : DataSpace d) :=
    ⟨R, R + 1, hRpos, by linarith⟩
  let β : DataSpace d → ℝ := bump
  let χ : (Fin n → DataSpace d) → ℝ := fun z => ∏ i : Fin n, β (z i)
  let K : Set (Fin n → DataSpace d) :=
    Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : DataSpace d) (R + 1))
  let U : Set (Fin n → DataSpace d) := {z | ∀ i : Fin n, ‖z i‖ < R}
  have hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β := by
    simpa [β] using bump.contDiff
  have hβ_compact : HasCompactSupport β := by
    simpa [β] using bump.hasCompactSupport
  have hβ_nonneg : ∀ x : DataSpace d, 0 ≤ β x := by
    intro x; simpa [β] using bump.nonneg
  have hβ_le_one : ∀ x : DataSpace d, β x ≤ 1 := by
    intro x; simpa [β] using bump.le_one
  have hβ_one : ∀ x : DataSpace d, ‖x‖ ≤ R → β x = 1 := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : DataSpace d) R := by
      simpa [Metric.mem_closedBall] using hx
    simpa [β] using bump.one_of_mem_closedBall hx'
  have hβ_zero_outside : ∀ x : DataSpace d, R + 1 < ‖x‖ → β x = 0 := by
    intro x hx
    by_contra hne
    have hsuppβ : Function.support β = Metric.ball (0 : DataSpace d) (R + 1) := by
      simpa [β, bump] using bump.support_eq
    have hmem : x ∈ Metric.ball (0 : DataSpace d) (R + 1) := by
      simpa [hsuppβ] using (show x ∈ Function.support β from hne)
    have hlt : ‖x‖ < R + 1 := by simpa [Metric.mem_ball] using hmem
    linarith
  have hβ_grad_bound : ∀ a : Fin d,
      ∃ Ba : ℝ, 0 ≤ Ba ∧ ∀ x : DataSpace d, |pderiv β x a| ≤ Ba := by
    intro a
    have hcont_g : Continuous (fun x : DataSpace d => |pderiv β x a|) := by
      have hf : Continuous (fderiv ℝ β) := by
        exact hβ_smooth.continuous_fderiv (by simp)
      exact (hf.clm_apply continuous_const).abs
    have himg_compact : IsCompact ((fun x : DataSpace d => |pderiv β x a|) ''
        Metric.closedBall (0 : DataSpace d) (R + 1)) :=
      (isCompact_closedBall (0 : DataSpace d) (R + 1)).image hcont_g
    rcases himg_compact.bddAbove with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right M 0, ?_⟩
    intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hxmem : x ∈ Metric.closedBall (0 : DataSpace d) (R + 1) := by
        simpa [Metric.mem_closedBall] using hx
      have hxval : |pderiv β x a| ∈ (fun y : DataSpace d => |pderiv β y a|) ''
          Metric.closedBall (0 : DataSpace d) (R + 1) := ⟨x, hxmem, rfl⟩
      exact le_trans (hM hxval) (le_max_left M 0)
    · have hxgt : R + 1 < ‖x‖ := lt_of_not_ge hx
      have hnot_ts : x ∉ tsupport (fderiv ℝ β) := by
        intro hmem
        have hsub := tsupport_fderiv_subset ℝ (f := β)
        have hmemβ : x ∈ tsupport β := hsub hmem
        have htsβ : tsupport β = Metric.closedBall (0 : DataSpace d) (R + 1) := by
          simpa [β, bump] using bump.tsupport_eq
        rw [htsβ] at hmemβ
        have hle : ‖x‖ ≤ R + 1 := by simpa [Metric.mem_closedBall] using hmemβ
        linarith
      have hzero_fderiv : fderiv ℝ β x = 0 := by
        by_contra hne
        exact hnot_ts (subset_closure hne)
      have hp0 : pderiv β x a = 0 := by
        simp [pderiv, hzero_fderiv]
      rw [hp0, abs_zero]
      exact le_max_right M 0
  let Ba : Fin d → ℝ := fun a => Classical.choose (hβ_grad_bound a)
  have hBa_spec : ∀ a : Fin d,
      0 ≤ Ba a ∧ ∀ x : DataSpace d, |pderiv β x a| ≤ Ba a :=
    fun a => Classical.choose_spec (hβ_grad_bound a)
  let B : ℝ := ∑ a : Fin d, Ba a
  have hB_nonneg : 0 ≤ B := by
    exact Finset.sum_nonneg (fun a _ => (hBa_spec a).1)
  have hB_bound : ∀ (a : Fin d) (x : DataSpace d), |pderiv β x a| ≤ B := by
    intro a x
    exact le_trans ((hBa_spec a).2 x)
      (Finset.single_le_sum (fun b _ => (hBa_spec b).1) (Finset.mem_univ a))
  have hprod_smooth : ∀ (h : Fin n → DataSpace d → ℝ),
      (∀ i : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h i)) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Fin n → DataSpace d => ∏ i : Fin n, h i (z i)) := by
    intro h hh
    have aux : ∀ s : Finset (Fin n),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : Fin n → DataSpace d => ∏ i ∈ s, h i (z i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.prod_empty]
          exact contDiff_const
      | insert a s ha ih =>
          have ha_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun z : Fin n → DataSpace d => h a (z a)) :=
            (hh a).comp (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin n => DataSpace d) a).contDiff
          have hmul := ha_smooth.mul ih
          simpa [Finset.prod_insert ha] using hmul
    simpa using aux Finset.univ
  have hχ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := by
    simpa [χ] using hprod_smooth (fun _ : Fin n => β) (fun _ : Fin n => hβ_smooth)
  have hK_compact : IsCompact K := by
    simpa [K] using isCompact_univ_pi
      (fun _ : Fin n => isCompact_closedBall (0 : DataSpace d) (R + 1))
  have hχ_support_subset_K : Function.support χ ⊆ K := by
    intro z hz
    have hall : ∀ i : Fin n, β (z i) ≠ 0 := by
      intro i
      exact (Finset.prod_ne_zero_iff.mp (by simpa [χ] using hz)) i (Finset.mem_univ i)
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    have hmem : z i ∈ Function.support β := hall i
    have hsuppβ : Function.support β = Metric.ball (0 : DataSpace d) (R + 1) := by
      simpa [β, bump] using bump.support_eq
    rw [hsuppβ] at hmem
    rw [Metric.mem_closedBall]
    have hlt : dist (z i) 0 < R + 1 := by simpa [Metric.mem_ball] using hmem
    exact le_of_lt hlt
  have hK0_subset_U : K0 ⊆ U := by
    intro z hz i
    exact hR z hz i
  have hU_subset_K : U ⊆ K := by
    intro z hz
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    rw [Metric.mem_closedBall]
    have hzi : ‖z i‖ < R := hz i
    have hdist : dist (z i) 0 = ‖z i‖ := by simp
    rw [hdist]
    linarith
  have hF_support_subset_U : Function.support F ⊆ U := by
    intro z hz
    have hzts : z ∈ tsupport F := subset_closure hz
    exact hK0_subset_U (by simpa [K0] using hzts)
  have hχ_one_on_U : ∀ z ∈ U, χ z = 1 := by
    intro z hz
    have hcoord : ∀ i : Fin n, β (z i) = 1 := by
      intro i
      exact hβ_one (z i) (le_of_lt (hz i))
    simp [χ, hcoord]
  have hχ_in_unit : ∀ z : Fin n → DataSpace d, 0 ≤ χ z ∧ χ z ≤ 1 := by
    intro z
    constructor
    · exact Finset.prod_nonneg (fun i _ => hβ_nonneg (z i))
    · have hprod : ∏ i : Fin n, β (z i) ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod (fun i _ => hβ_nonneg (z i)) (fun i _ => hβ_le_one (z i))
      simpa [χ] using hprod
  have hχ_deriv : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => χ (Function.update z i y)) (z i) a =
        pderiv β (z i) a * ∏ l ∈ Finset.univ.erase i, β (z l) := by
    intro z i a
    let C : ℝ := ∏ l ∈ Finset.univ.erase i, β (z l)
    have hfun : (fun y : DataSpace d => χ (Function.update z i y)) =
        fun y => β y * C := by
      funext y
      simp only [χ, C]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun l => β ((Function.update z i y) l)) (Finset.mem_univ i)]
      rw [show Function.update z i y i = y by simp]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      simp [Function.update_of_ne hli]
    have hβ_diff : DifferentiableAt ℝ β (z i) :=
      hβ_smooth.contDiffAt.differentiableAt (by simp)
    have hfd : HasFDerivAt (fun y => β y * C) (C • fderiv ℝ β (z i)) (z i) :=
      hβ_diff.hasFDerivAt.mul_const C
    have hfd_eq : fderiv ℝ (fun y => β y * C) (z i) = C • fderiv ℝ β (z i) :=
      hfd.fderiv
    rw [hfun]
    change fderiv ℝ (fun y : DataSpace d => β y * C) (z i) (Pi.single a 1) =
      pderiv β (z i) a * C
    rw [hfd_eq]
    change C * pderiv β (z i) a = pderiv β (z i) a * C
    exact mul_comm _ _
  have hχ_deriv_bound : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => χ (Function.update z i y)) (z i) a| ≤ B := by
    intro z i a
    rw [hχ_deriv z i a, abs_mul]
    have hprod_nonneg : 0 ≤ ∏ l ∈ Finset.univ.erase i, β (z l) :=
      Finset.prod_nonneg (fun l _ => hβ_nonneg (z l))
    have hprod_le_one : ∏ l ∈ Finset.univ.erase i, β (z l) ≤ 1 := by
      have hprod : ∏ l ∈ Finset.univ.erase i, β (z l) ≤
          ∏ _l ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.prod_le_prod (fun l _ => hβ_nonneg (z l))
          (fun l _ => hβ_le_one (z l))
      simpa using hprod
    have hprod_abs : |∏ l ∈ Finset.univ.erase i, β (z l)| ≤ 1 := by
      rw [abs_of_nonneg hprod_nonneg]
      exact hprod_le_one
    have hmul_bound := mul_le_mul (hB_bound a (z i)) hprod_abs (abs_nonneg _) hB_nonneg
    simpa using hmul_bound
  have hGsmooth : ∀ k : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G k) := by
    intro k
    rcases hGtensor k with ⟨m, c, f, hsc, hrepr⟩
    have hsum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Fin n → DataSpace d => ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)) := by
      apply ContDiff.sum
      intro j _
      have hprod : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : Fin n → DataSpace d => ∏ i : Fin n, f j i (z i)) :=
        hprod_smooth (fun i => f j i) (fun i => (hsc j i).1)
      exact contDiff_const.mul hprod
    have heq : G k = fun z : Fin n → DataSpace d =>
        ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i) := funext hrepr
    rw [heq]
    exact hsum
  let G' : ℕ → (Fin n → DataSpace d) → ℝ := fun k z => χ z * G k z
  let η : ℕ → ℝ := fun k => (B + 1) * ε k
  have hη_pos : ∀ k : ℕ, 0 < η k := by
    intro k
    exact mul_pos (by linarith) (hεpos k)
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    simpa [η] using hεtend.const_mul (B + 1)
  have hsupp : ∀ k : ℕ,
      Function.support F ⊆ K ∧ Function.support (G' k) ⊆ K := by
    intro k
    constructor
    · exact subset_trans hF_support_subset_U hU_subset_K
    · intro z hz
      apply hχ_support_subset_K
      intro hχ0
      apply hz
      simp [G', hχ0]
  have hG'_smooth : ∀ k : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G' k) := by
    intro k
    simpa [G'] using hχ_smooth.mul (hGsmooth k)
  have hG'_tensor : ∀ k : ℕ, ∃ (m : ℕ) (c : Fin m → ℝ)
      (f : Fin m → Fin n → DataSpace d → ℝ),
      (∀ (j : Fin m) (i : Fin n), SmoothCompactSupport (f j i)) ∧
      ∀ z : Fin n → DataSpace d,
        G' k z = ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i) := by
    intro k
    rcases hGtensor k with ⟨m, c, f, hsc, hrepr⟩
    refine ⟨m, c, fun j i x => β x * f j i x, ?_, ?_⟩
    · intro j i
      refine ⟨hβ_smooth.mul (hsc j i).1, ?_⟩
      have hsub : Function.support (fun x : DataSpace d => β x * f j i x) ⊆
          Function.support β := by
        intro x hx
        exact left_ne_zero_of_mul hx
      have hts : tsupport (fun x : DataSpace d => β x * f j i x) ⊆ tsupport β :=
        closure_mono hsub
      exact hβ_compact.of_isClosed_subset isClosed_closure hts
    · intro z
      calc
        G' k z = χ z * G k z := rfl
        _ = (∏ i : Fin n, β (z i)) *
              (∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)) := by
              rw [hrepr z]
        _ = ∑ j : Fin m, (∏ i : Fin n, β (z i)) *
              (c j * ∏ i : Fin n, f j i (z i)) := by
              rw [Finset.mul_sum]
        _ = ∑ j : Fin m, c j *
              ((∏ i : Fin n, β (z i)) * ∏ i : Fin n, f j i (z i)) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ j : Fin m, c j *
              ∏ i : Fin n, (β (z i) * f j i (z i)) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.prod_mul_distrib]
  have hG'_val : ∀ (k : ℕ) (z : Fin n → DataSpace d), |G' k z - F z| ≤ η k := by
    intro k z
    have hχF : χ z * F z = F z := by
      by_cases hzF : F z = 0
      · simp [hzF]
      · have hzU : z ∈ U := hF_support_subset_U hzF
        rw [hχ_one_on_U z hzU, one_mul]
    have hG'eq : G' k z - F z = χ z * (G k z - F z) := by
      calc
        G' k z - F z = χ z * G k z - χ z * F z := by rw [hχF]
        _ = χ z * (G k z - F z) := by ring
    rw [hG'eq, abs_mul]
    have hχabs : |χ z| ≤ 1 := by
      rw [abs_of_nonneg (hχ_in_unit z).1]
      exact (hχ_in_unit z).2
    have hdiff : |G k z - F z| ≤ ε k := hGval k z
    have h1 : |χ z| * |G k z - F z| ≤ 1 * ε k :=
      mul_le_mul hχabs hdiff (abs_nonneg _) zero_le_one
    have h2 : (1 : ℝ) * ε k ≤ (B + 1) * ε k :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hεpos k))
    simpa [η] using le_trans h1 h2
  have hblock_pderiv : ∀ (Φ : (Fin n → DataSpace d) → ℝ)
      (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DifferentiableAt ℝ Φ z →
      pderiv (fun y : DataSpace d => Φ (Function.update z i y)) (z i) a =
        fderiv ℝ Φ z (Pi.single i (Pi.single a (1 : ℝ))) := by
    intro Φ z i a hΦ
    let L : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
      ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))
    have hupd : HasFDerivAt (Function.update z i) L (z i) := by
      simpa [L] using hasFDerivAt_update (𝕜 := ℝ) z (z i)
    have hcomp : HasFDerivAt (fun y : DataSpace d => Φ (Function.update z i y))
        ((fderiv ℝ Φ z).comp L) (z i) := by
      have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ z) (Function.update z i (z i)) := by
        simpa using hΦ.hasFDerivAt
      exact hΦ'.comp (z i) hupd
    rw [pderiv, hcomp.fderiv]
    change (fderiv ℝ Φ z) (L (Pi.single a (1 : ℝ))) = _
    congr 1
    ext j k
    by_cases hji : j = i
    · subst j
      simp [L, ContinuousLinearMap.pi_apply, Pi.single_apply]
    · simp [L, ContinuousLinearMap.pi_apply, Pi.single_apply, hji]
  have hG'_pderiv_formula : ∀ (k : ℕ) (z : Fin n → DataSpace d)
      (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a =
        pderiv (fun y : DataSpace d => χ (Function.update z i y)) (z i) a * G k z +
        χ z * pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a := by
    intro k z i a
    have hχ_line : DifferentiableAt ℝ
        (fun y : DataSpace d => χ (Function.update z i y)) (z i) := by
      have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : DataSpace d => χ (Function.update z i y)) :=
        hχ_smooth.comp (contDiff_update ((⊤ : ℕ∞) : WithTop ℕ∞) z i)
      exact hcomp.contDiffAt.differentiableAt (by simp)
    have hG_line : DifferentiableAt ℝ
        (fun y : DataSpace d => G k (Function.update z i y)) (z i) := by
      have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : DataSpace d => G k (Function.update z i y)) :=
        (hGsmooth k).comp (contDiff_update ((⊤ : ℕ∞) : WithTop ℕ∞) z i)
      exact hcomp.contDiffAt.differentiableAt (by simp)
    have hmul := fderiv_mul hχ_line hG_line
    have hfun : (fun y : DataSpace d => G' k (Function.update z i y)) =
        (fun y : DataSpace d => χ (Function.update z i y)) *
          (fun y : DataSpace d => G k (Function.update z i y)) := by
      funext y
      rfl
    rw [pderiv, hfun, hmul]
    simp [pderiv, Function.update_eq_self, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
    ring
  have hG'_deriv : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ η k := by
    intro k z i a
    by_cases hzU : z ∈ U
    · have hpχ0 : pderiv (fun y : DataSpace d => χ (Function.update z i y))
          (z i) a = 0 := by
        have hball : Metric.ball (0 : DataSpace d) R ∈ 𝓝 (z i) :=
          Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hzU i)
        have hev : (fun y : DataSpace d => β y) =ᶠ[𝓝 (z i)] (fun _ => 1) := by
          filter_upwards [hball] with y hy
          exact hβ_one y (le_of_lt (by simpa [Metric.mem_ball] using hy))
        have hβ_fd0 : fderiv ℝ β (z i) = 0 := by
          rw [hev.fderiv_eq]
          simp
        have hpβ0 : pderiv β (z i) a = 0 := by
          simp [pderiv, hβ_fd0]
        rw [hχ_deriv z i a, hpβ0, zero_mul]
      have hderiv_eq : pderiv (fun y : DataSpace d => G' k (Function.update z i y))
            (z i) a =
          pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a := by
        rw [hG'_pderiv_formula k z i a, hpχ0, hχ_one_on_U z hzU]
        ring
      rw [hderiv_eq]
      have hεle : ε k ≤ η k := by
        have h1 : (1 : ℝ) * ε k ≤ (B + 1) * ε k :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hεpos k))
        simpa [η] using h1
      exact le_trans (hGderiv k z i a) hεle
    · have hzF : F z = 0 := by
        by_contra hne
        exact hzU (hF_support_subset_U hne)
      have htsFsubU : tsupport F ⊆ U := by
        simpa [K0] using hK0_subset_U
      have hnot_ts_fd : z ∉ tsupport (fderiv ℝ F) := by
        intro hmem
        exact hzU (htsFsubU (tsupport_fderiv_subset ℝ (f := F) hmem))
      have hF_fd0 : fderiv ℝ F z = 0 := by
        by_contra hne
        exact hnot_ts_fd (subset_closure hne)
      have hFdiffz : DifferentiableAt ℝ F z :=
        hF.1.contDiffAt.differentiableAt (by simp)
      have hpF0 : pderiv (fun y : DataSpace d => F (Function.update z i y))
          (z i) a = 0 := by
        rw [hblock_pderiv F z i a hFdiffz]
        simp [hF_fd0]
      have hG_z : |G k z| ≤ ε k := by
        simpa [hzF] using hGval k z
      have hG_der : |pderiv (fun y : DataSpace d => G k (Function.update z i y))
          (z i) a| ≤ ε k := by
        simpa [hpF0] using hGderiv k z i a
      have hχabs : |χ z| ≤ 1 := by
        rw [abs_of_nonneg (hχ_in_unit z).1]
        exact (hχ_in_unit z).2
      have hterm1 : |pderiv (fun y : DataSpace d => χ (Function.update z i y))
            (z i) a * G k z| ≤ B * ε k := by
        rw [abs_mul]
        exact mul_le_mul (hχ_deriv_bound z i a) hG_z (abs_nonneg _) hB_nonneg
      have hterm2 : |χ z * pderiv (fun y : DataSpace d => G k (Function.update z i y))
            (z i) a| ≤ 1 * ε k := by
        rw [abs_mul]
        exact mul_le_mul hχabs hG_der (abs_nonneg _) zero_le_one
      have htri : |pderiv (fun y : DataSpace d => G' k (Function.update z i y))
            (z i) a -
          pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤
          B * ε k + 1 * ε k := by
        rw [hG'_pderiv_formula k z i a, hpF0, sub_zero]
        exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
      calc
        |pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a -
          pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤
            B * ε k + 1 * ε k := htri
        _ = η k := by
          simp [η]
          ring
  have hG'_meas : ∀ k : ℕ, Measurable (G' k) ∧
      ∀ (i : Fin n) (a : Fin d),
        Measurable (fun z : Fin n → DataSpace d =>
          pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a) ∧
        ∀ z : Fin n → DataSpace d,
          HasDerivAt
            (fun s : ℝ =>
              G' k (Function.update z i (Function.update (z i) a s)))
            (pderiv (fun y : DataSpace d => G' k (Function.update z i y)) (z i) a)
            (z i a) := by
    intro k
    constructor
    · exact (hG'_smooth k).continuous.measurable
    · intro i a
      constructor
      · have hcont_fd : Continuous (fun z : Fin n → DataSpace d =>
            fderiv ℝ (G' k) z (Pi.single i (Pi.single a (1 : ℝ)))) := by
          have hf : Continuous (fderiv ℝ (G' k)) :=
            (hG'_smooth k).continuous_fderiv (by simp)
          exact hf.clm_apply continuous_const
        have hfun_eq : (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => G' k (Function.update z i y))
              (z i) a) =
            fun z : Fin n → DataSpace d =>
              fderiv ℝ (G' k) z (Pi.single i (Pi.single a (1 : ℝ))) := by
          funext z
          exact hblock_pderiv (G' k) z i a
            ((hG'_smooth k).contDiffAt.differentiableAt (by simp))
        rw [hfun_eq]
        exact hcont_fd.measurable
      · intro z
        let Ψ : DataSpace d → ℝ := fun y => G' k (Function.update z i y)
        have hΨ_diff : DifferentiableAt ℝ Ψ (z i) := by
          have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ :=
            (hG'_smooth k).comp (contDiff_update ((⊤ : ℕ∞) : WithTop ℕ∞) z i)
          exact hcomp.contDiffAt.differentiableAt (by simp)
        have hlin : HasDerivAt (fun s : ℝ => Function.update (z i) a s)
            (Pi.single a (1 : ℝ)) (z i a) := by
          have hupd :=
            (hasFDerivAt_update (𝕜 := ℝ) (z i) (i := a) (z i a)).hasDerivAt
          have hpi : (ContinuousLinearMap.pi
              (Pi.single a (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ) =
              Pi.single (M := fun _ : Fin d => ℝ) a (1 : ℝ) := by
            ext j
            by_cases hja : j = a
            · subst j
              simp [ContinuousLinearMap.pi_apply]
            · simp [hja, ContinuousLinearMap.pi_apply]
          rw [hpi] at hupd
          exact hupd
        have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ (z i))
            (Function.update (z i) a (z i a)) := by
          simpa using hΨ_diff.hasFDerivAt
        have hcomp_deriv := HasFDerivAt.comp_hasDerivAt (z i a) hΨ' hlin
        simpa [Ψ, pderiv] using hcomp_deriv
  refine ⟨K, G', η, hK_compact, hη_pos, hη_tend, hsupp, hG'_smooth,
    hG'_tensor, hG'_val, hG'_deriv, hG'_meas⟩
  /- @proof-region region.target-node.session.c5a08de29d71d753 end -/

end Statlib.Imported

