import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_621317018_94911e4b_63102dc2

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem huber_truncated_score_tail_bound_2d1dc581 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (beta t tau : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2)
    (ht : 0 < t) (htau : 0 < tau)
    (hmoment : avgErrMoment μ Y X betaStar beta < ⊤)
    (hthresh : (avgErrMoment μ Y X betaStar beta).toReal * (n : ℝ) / t ≤ tau ^ beta),
    μ.real {ω : Ω |
      0 < maxInfNorm (fun i j => X i ω j) ∧
        2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
          Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2)} ≤
      2 * (d : ℝ) * Real.exp (-t) := by
  /- @proof-region region.target-node.session.e472a0b306aca67c begin -/
  classical
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX hiid hint hcenter
    beta t tau hbeta1 hbeta2 ht htau hmoment hthresh
  let L : Ω → ℝ := fun ω => maxInfNorm (fun i r => X i ω r)
  let S : Ω → Fin d → ℝ := fun ω j =>
    (-(n : ℝ)⁻¹) * ∑ i : Fin n, X i ω j *
      max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)
  let A : Fin d → Set Ω := fun j =>
    {ω : Ω | 0 < L ω ∧ 2 * L ω * tau * t / (n : ℝ) ≤ |S ω j|}
  have hclip : ∀ r : ℝ,
      max (-tau) (min r tau) = tau * max (-1) (min (r / tau) 1) := by
    intro r
    by_cases h1 : r ≤ -tau
    · have hrt : r ≤ tau := by linarith
      have hdiv : r / tau ≤ -1 := by
        rw [div_le_iff₀ htau]
        linarith
      have hdiv1 : r / tau ≤ 1 := by linarith
      rw [min_eq_left hrt, max_eq_left h1, min_eq_left hdiv1, max_eq_left hdiv]
      ring
    · have h1' : -tau < r := lt_of_not_ge h1
      by_cases h2 : tau ≤ r
      · have hdiv : 1 ≤ r / tau := by
          rw [le_div_iff₀ htau]
          linarith
        rw [min_eq_right h2, max_eq_right (by linarith : -tau ≤ tau)]
        have hmin : min (r / tau) 1 = 1 := min_eq_right hdiv
        rw [hmin, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        ring
      · have hlt : r < tau := lt_of_not_ge h2
        have hdiv_lo : -1 ≤ r / tau := by
          rw [le_div_iff₀ htau]
          linarith
        have hdiv_hi : r / tau ≤ 1 := by
          rw [div_le_iff₀ htau]
          linarith
        rw [min_eq_left hlt.le, max_eq_right h1'.le]
        have hmin : min (r / tau) 1 = r / tau := min_eq_left hdiv_hi
        rw [hmin, max_eq_right hdiv_lo]
        field_simp [htau.ne']
  have hS : ∀ (ω : Ω) (j : Fin d),
      S ω j =
        (-((n : ℝ)⁻¹ * ∑ i : Fin n,
          X i ω j * (tau * max (-1) (min
            ((resid (Y i ω) (X i ω) betaStar) / tau) 1)))) := by
    intro ω j
    dsimp [S]
    have hsum :
        (∑ i : Fin n, X i ω j *
            max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) =
          ∑ i : Fin n, X i ω j *
            (tau * max (-1) (min
              ((resid (Y i ω) (X i ω) betaStar) / tau) 1)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hclip (resid (Y i ω) (X i ω) betaStar)]
    rw [hsum]
    ring
  have hcoord : ∀ j : Fin d, μ.real (A j) ≤ 2 * Real.exp (-t) := by
    intro j
    have hchild := huber_truncated_score_coordinate_tail_94911e4b
      μ n d hn hd j Y X betaStar hY hX hiid hint hcenter
      beta hbeta1 hbeta2 t ht tau htau hmoment hthresh
    have hset : {ω : Ω |
        maxInfNorm (fun i r => X i ω r) > 0 ∧
        2 * maxInfNorm (fun i r => X i ω r) * tau * t / (n : ℝ) ≤
          |(-((n : ℝ)⁻¹ * ∑ i : Fin n,
            X i ω j * (tau * max (-1) (min
              ((resid (Y i ω) (X i ω) betaStar) / tau) 1))))|} = A j := by
      ext ω
      simp only [A, L, Set.mem_setOf_eq, gt_iff_lt]
      rw [← hS ω j]
    rw [← hset]
    exact hchild
  have hgeom : ∀ ω : Ω, 0 < L ω →
      2 * L ω * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
        Real.sqrt (∑ j : Fin d, (S ω j) ^ 2) →
      ∃ j : Fin d, 2 * L ω * tau * t / (n : ℝ) ≤ |S ω j| := by
    intro ω hL hsum
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let base : ℝ := 2 * L ω * tau * t / (n : ℝ)
    let M : ℝ := (Finset.univ : Finset (Fin d)).sup'
      Finset.univ_nonempty (fun j => |S ω j|)
    obtain ⟨jM, -, hjM⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Fin d)))
      (H := Finset.univ_nonempty) (fun j => |S ω j|)
    change M = |S ω jM| at hjM
    have hM_nonneg : 0 ≤ M := by
      rw [hjM]
      exact abs_nonneg _
    have hleM : ∀ j ∈ (Finset.univ : Finset (Fin d)), |S ω j| ≤ M := by
      intro j hj
      exact Finset.le_sup' (fun r : Fin d => |S ω r|) hj
    have hsq : ∀ j ∈ (Finset.univ : Finset (Fin d)), (S ω j) ^ 2 ≤ M ^ 2 := by
      intro j hj
      have h := hleM j hj
      rw [← sq_abs (S ω j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsum_le : (∑ j : Fin d, (S ω j) ^ 2) ≤ (d : ℝ) * M ^ 2 := by
      calc
        (∑ j : Fin d, (S ω j) ^ 2)
            ≤ ∑ _j : Fin d, M ^ 2 := Finset.sum_le_sum hsq
        _ = (d : ℝ) * M ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hsqrt_le : Real.sqrt (∑ j : Fin d, (S ω j) ^ 2) ≤
        Real.sqrt ((d : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_le
    have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hd)
    have hbase_eq : 2 * L ω * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) =
        Real.sqrt (d : ℝ) * base := by
      dsimp [base]
      ring
    have hsqrt_prod : Real.sqrt ((d : ℝ) * M ^ 2) =
        Real.sqrt (d : ℝ) * M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM_nonneg]
    have hdB_le : Real.sqrt (d : ℝ) * base ≤ Real.sqrt (d : ℝ) * M := by
      calc
        Real.sqrt (d : ℝ) * base
            = 2 * L ω * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) := hbase_eq.symm
        _ ≤ Real.sqrt (∑ j : Fin d, (S ω j) ^ 2) := hsum
        _ ≤ Real.sqrt ((d : ℝ) * M ^ 2) := hsqrt_le
        _ = Real.sqrt (d : ℝ) * M := hsqrt_prod
    have hbase_le_M : base ≤ M := by
      by_contra hle
      have hlt : M < base := lt_of_not_ge hle
      have hlt' := mul_lt_mul_of_pos_left hlt hsqrt_d_pos
      linarith
    refine ⟨jM, ?_⟩
    dsimp [base] at hbase_le_M
    rwa [hjM] at hbase_le_M
  let E : Set Ω := {ω : Ω | 0 < L ω ∧
      2 * L ω * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
        Real.sqrt (∑ j : Fin d, (S ω j) ^ 2)}
  have hsubset : E ⊆ ⋃ j : Fin d, A j := by
    intro ω hω
    rcases hω with ⟨hL, hc⟩
    obtain ⟨j, hj⟩ := hgeom ω hL hc
    exact Set.mem_iUnion.mpr ⟨j, hL, hj⟩
  have hUnionLe : μ.real (⋃ j : Fin d, A j) ≤
      ∑ j : Fin d, μ.real (A j) := by
    have heq : (⋃ j : Fin d, A j) =
        ⋃ j ∈ (Finset.univ : Finset (Fin d)), A j := by
      ext ω
      simp
    rw [heq]
    simpa using (measureReal_biUnion_finset_le
      (s := (Finset.univ : Finset (Fin d))) (f := A))
  have hsumA : (∑ j : Fin d, μ.real (A j)) ≤
      (d : ℝ) * (2 * Real.exp (-t)) := by
    calc
      (∑ j : Fin d, μ.real (A j)) ≤ ∑ _j : Fin d, 2 * Real.exp (-t) :=
        Finset.sum_le_sum (fun j _ => hcoord j)
      _ = (d : ℝ) * (2 * Real.exp (-t)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hmeasure : μ.real E ≤ 2 * (d : ℝ) * Real.exp (-t) := by
    calc
      μ.real E ≤ μ.real (⋃ j : Fin d, A j) := measureReal_mono hsubset
      _ ≤ ∑ j : Fin d, μ.real (A j) := hUnionLe
      _ ≤ (d : ℝ) * (2 * Real.exp (-t)) := hsumA
      _ = 2 * (d : ℝ) * Real.exp (-t) := by ring
  simpa [E, L, S] using hmeasure
  /- @proof-region region.target-node.session.e472a0b306aca67c end -/

end Statlib.Imported

