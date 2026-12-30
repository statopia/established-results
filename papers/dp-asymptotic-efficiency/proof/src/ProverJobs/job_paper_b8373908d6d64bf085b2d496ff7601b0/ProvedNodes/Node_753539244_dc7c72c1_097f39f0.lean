import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem qzero_euclidean_control_dc7c72c1 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (P0 : ProbabilityMeasure X) (s : X → Vec p)
    (hs : Measurable s) (hsL2 : MemLp s 2 (P0 : Measure X))
    (hFisher : (fisher (P0 : Measure X) s).PosDef),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : Vec p, ‖h‖ ≤ K * qZero (P0 : Measure X) s h := by
  /- @proof-region region.target-node.session.ce2b991a159d63ee begin -/
  intro X _ p P0 s hs hsL2 hFisher
  let μ : Measure X := P0
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ h : Vec p, ‖h‖ ≤ K * qZero μ s h
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P0 : Measure X))
  have hcoord (i : Fin p) : MemLp (fun x => s x i) 2 μ := by
    let L : Vec p →L[ℝ] ℝ := EuclideanSpace.proj i
    exact L.lipschitz.comp_memLp (by simp) hsL2
  have hprod (i j : Fin p) : Integrable (fun x => s x i * s x j) μ := by
    exact (hcoord i).integrable_mul (hcoord j)
  have hins (h : Vec p) (x : X) : scoreEval s h x = inner ℝ h (s x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold scoreEval dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    change h i * s x i = s x i * star (h i)
    simp [mul_comm]
  have hint (h : Vec p) : Integrable (scoreEval s h) μ := by
    unfold scoreEval
    apply integrable_finset_sum
    intro i hi
    exact (((hcoord i).integrable (by norm_num)).const_mul (h i))
  have hsq (h : Vec p) :
      (∫ x, (scoreEval s h x)^2 ∂μ) = dotProduct (star h.ofLp) ((fisher μ s).mulVec h.ofLp) := by
    have hterm (i j : Fin p) : Integrable (fun x => (h i * h j) * (s x i * s x j)) μ :=
      (hprod i j).const_mul _
    calc
      (∫ x, (scoreEval s h x)^2 ∂μ) =
          ∫ x, ∑ i : Fin p, ∑ j : Fin p, (h i * h j) * (s x i * s x j) ∂μ := by
        congr 1
        funext x
        simp only [scoreEval, pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin p, ∫ x, ∑ j : Fin p, (h i * h j) * (s x i * s x j) ∂μ := by
        apply integral_finset_sum
        intro i hi
        exact integrable_finset_sum _ (fun j _ => hterm i j)
      _ = dotProduct (star h.ofLp) ((fisher μ s).mulVec h.ofLp) := by
        unfold dotProduct Matrix.mulVec
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finset_sum _ (fun j _ => hterm i j)]
        change (∑ j : Fin p, ∫ x, (h i * h j) * (s x i * s x j) ∂μ) =
          star (h i) * ∑ j : Fin p, fisher μ s i j * h j
        simp only [Finset.mul_sum, integral_const_mul]
        apply Finset.sum_congr rfl
        intro j hj
        change (h i * h j) * (∫ x, s x i * s x j ∂μ) =
          star (h i) * ((∫ x, s x i * s x j ∂μ) * h j)
        simp only [show star (h i) = h i by simp]
        ring
  have hnonneg (h : Vec p) : 0 ≤ qZero μ s h := by
    unfold qZero
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _)
  have hpos (h : Vec p) (hh : h ≠ 0) : 0 < qZero μ s h := by
    by_contra! hn
    have hz : qZero μ s h = 0 := le_antisymm hn (hnonneg h)
    have hi : (∫ x, |scoreEval s h x| ∂μ) = 0 := by
      unfold qZero at hz
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (scoreEval s h x))
      (hint h).abs).mp hi
    have hzero : (∫ x, (scoreEval s h x)^2 ∂μ) = 0 := by
      calc
        (∫ x, (scoreEval s h x)^2 ∂μ) = ∫ _ : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          change |scoreEval s h x| = 0 at hx
          simp [abs_eq_zero.mp hx]
        _ = 0 := by simp
    have hp := hFisher.dotProduct_mulVec_pos (x := h.ofLp) (by
      intro he
      apply hh
      ext i
      exact congrFun he i)
    rw [← hsq, hzero] at hp
    exact (lt_irrefl 0) hp
  have hhom (c : ℝ) (h : Vec p) : qZero μ s (c • h) = |c| * qZero μ s h := by
    have he (x : X) : scoreEval s (c • h) x = c * scoreEval s h x := by
      unfold scoreEval
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change (c * h i) * s x i = c * (h i * s x i)
        ring
    simp only [qZero, he, abs_mul, integral_const_mul]
    ring
  have hcont : Continuous (qZero μ s) := by
    have hnorm : Integrable (fun x => ‖s x‖) μ :=
      (hsL2.integrable (by norm_num)).norm
    let c : NNReal := ⟨(1 / 2 : ℝ) * ∫ x, ‖s x‖ ∂μ,
      mul_nonneg (by norm_num) (integral_nonneg fun x => norm_nonneg _)⟩
    apply LipschitzWith.continuous (K := c)
    rw [lipschitzWith_iff_dist_le_mul]
    intro h k
    rw [Real.dist_eq, dist_eq_norm]
    let f : X → ℝ := fun x => |scoreEval s h x| - |scoreEval s k x|
    have hf : Integrable f μ := (hint h).abs.sub (hint k).abs
    have hfb (x : X) : ‖f x‖ ≤ ‖h - k‖ * ‖s x‖ := by
      calc
        ‖f x‖ ≤ |scoreEval s h x - scoreEval s k x| := by
          rw [Real.norm_eq_abs]
          exact abs_abs_sub_abs_le_abs_sub _ _
        _ = |inner ℝ (h - k) (s x)| := by rw [hins, hins, inner_sub_left]
        _ ≤ ‖h - k‖ * ‖s x‖ := abs_real_inner_le_norm _ _
    have hle : ‖∫ x, f x ∂μ‖ ≤ ‖h - k‖ * ∫ x, ‖s x‖ ∂μ := by
      calc
        ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖h - k‖ * ‖s x‖ ∂μ := integral_mono hf.norm (hnorm.const_mul _) hfb
        _ = _ := integral_const_mul _ _
    have he : qZero μ s h - qZero μ s k = (1 / 2 : ℝ) * ∫ x, f x ∂μ := by
      unfold qZero f
      rw [integral_sub (hint h).abs (hint k).abs]
      ring
    rw [he, abs_mul, ← Real.norm_eq_abs]
    change |(1 / 2 : ℝ)| * ‖∫ x, f x ∂μ‖ ≤ ((1 / 2 : ℝ) * ∫ x, ‖s x‖ ∂μ) * ‖h - k‖
    rw [abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    calc
      _ ≤ (1 / 2 : ℝ) * (‖h - k‖ * ∫ x, ‖s x‖ ∂μ) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = _ := by ring
  let S := Metric.sphere (0 : Vec p) 1
  have hunit (h : Vec p) (hh : h ≠ 0) : ‖h‖⁻¹ • h ∈ S := by
    have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    change ‖h‖⁻¹ • h ∈ Metric.sphere (0 : Vec p) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn]
    field_simp
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec p) 1).exists_isMinOn hS hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      subst u
      have he : dist (0 : Vec p) 0 = 1 := Metric.mem_sphere.mp hu
      simpa using he
    have hm := hpos u hu0
    refine ⟨(qZero μ s u)⁻¹, by positivity, ?_⟩
    intro h
    by_cases hh : h = 0
    · subst h
      simp only [norm_zero]
      exact mul_nonneg (by positivity) (hnonneg _)
    have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hb : qZero μ s u ≤ qZero μ s (‖h‖⁻¹ • h) := hmin (hunit h hh)
    rw [hhom, abs_inv, abs_of_pos hn, inv_mul_eq_div] at hb
    have hb' : qZero μ s u * ‖h‖ ≤ qZero μ s h := (le_div_iff₀ hn).mp hb
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hb')
  · refine ⟨0, le_rfl, ?_⟩
    intro h
    have hh : h = 0 := by
      by_contra hc
      exact hS ⟨_, hunit h hc⟩
    simp [hh]
  /- @proof-region region.target-node.session.ce2b991a159d63ee end -/

end
end Statlib.Imported

