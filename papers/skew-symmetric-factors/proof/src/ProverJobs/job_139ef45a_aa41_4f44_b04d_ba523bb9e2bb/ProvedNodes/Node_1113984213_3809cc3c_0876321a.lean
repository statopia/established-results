import Statlib.RandomMatrix.MeasuresAreProbability
import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped BigOperators

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem empirical_semicircle_rank_transfer_3809cc3c : ∀ (A B : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ n : ℕ, (A n).IsHermitian)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (D : ℤ)
    (hRank : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (LinearMap.range (B n - A n).mulVecLin) : ℤ) ≤ D)
    (hConvA : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          ∑ j : Fin n, f ((hA n).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)))
        (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n})
        (𝓝 (∫ t : ℝ, f t ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure))),
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          ∑ j : Fin n, f ((hB n).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)))
        (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n})
        (𝓝 (∫ t : ℝ, f t ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure)) := by
  /- @proof-region region.target-node.session.9d3719107a723980 begin -/
  classical
  intro A B hA hB D hRank hConvA
  let F : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n}
  let a := fun n => (hA n).eigenvalues
  let b := fun n => (hB n).eigenvalues
  let C : ((n : ℕ) → Fin n → ℝ) → ℕ → ℝ → ℝ := fun v n x =>
    ((Finset.univ.filter (fun j : Fin n => v n j ≤ x)).card : ℝ) / (n : ℝ)
  have hC (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) (x : ℝ) :
      0 ≤ C v n x ∧ C v n x ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · by_cases hn : n = 0
      · simp [C, hn]
      · apply (div_le_iff₀ (show 0 < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)).2
        rw [one_mul]
        exact_mod_cast (show (Finset.univ.filter (fun j : Fin n => v n j ≤ x)).card ≤ n by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => v n j ≤ x))
  have hTail : ∀ᶠ n in F, 1 ≤ n := by
    exact (show F ≤ Filter.principal {n : ℕ | 1 ≤ n} from inf_le_right)
      (by simp)
  have hClose : ∀ᶠ n in F, ∀ x, |C b n x - C a n x| ≤ (n : ℝ)⁻¹ * (D : ℝ) := by
    filter_upwards [hTail, hRank.filter_mono (show F ≤ atTop from inf_le_left)] with n hn hr x
    have hbd : BddAbove (Set.range (fun x : ℝ => |C b n x - C a n x|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, rfl⟩
      rw [abs_le]
      have ha := hC a n y
      have hb := hC b n y
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    calc
      _ ≤ ⨆ y : ℝ, |C b n y - C a n y| := le_ciSup hbd x
      _ ≤ (n : ℝ)⁻¹ * (Module.finrank ℂ (LinearMap.range (B n - A n).mulVecLin) : ℝ) :=
        ext_empirical_spectral_distribution_rank_inequality_db4d645b n hn (B n) (A n) (hB n) (hA n)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by positivity)
  have hRate : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (D : ℝ)) F (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (D : ℝ)).mono_left
      (show F ≤ atTop from inf_le_left)
  have hReindex (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) :
      (∑ j : Fin n, f (hM.eigenvalues j)) =
        ∑ j : Fin n, f (hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)) := by
    calc
      _ = ∑ j : Fin (Fintype.card (Fin n)), f (hM.eigenvalues₀ j) := by
        unfold Matrix.IsHermitian.eigenvalues
        exact Equiv.sum_comp _ (fun j : Fin (Fintype.card (Fin n)) => f (hM.eigenvalues₀ j))
      _ = _ := by
        symm
        let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
          { toFun := Fin.cast (Fintype.card_fin n).symm
            invFun := Fin.cast (Fintype.card_fin n)
            left_inv := by intro i; ext; rfl
            right_inv := by intro i; ext; rfl }
        exact Equiv.sum_comp e (fun j => f (hM.eigenvalues₀ j))
  have hConv : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n, f (a n j)) F
        (𝓝 (∫ t : ℝ, f t ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure)) := by
    intro f
    have heq : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n, f (a n j)) =
        (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n,
          f ((hA n).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j))) := by
      funext n
      exact congrArg (fun r : ℝ => (n : ℝ)⁻¹ * r) (hReindex n (A n) (hA n) f)
    rw [heq]
    exact hConvA f
  let Emp (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) : Measure ℝ :=
    ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ j : Fin n, Measure.dirac (v n j)
  have hEmp (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
      Emp v n s = ENNReal.ofReal ((n : ℝ)⁻¹ *
        ((Finset.univ.filter (fun j : Fin n => v n j ∈ s)).card : ℝ)) := by
    have hsum : (∑ j : Fin n, (Measure.dirac (v n j)) s) =
        ((Finset.univ.filter (fun j : Fin n => v n j ∈ s)).card : ENNReal) := by
      simp [Measure.dirac_apply' _ hs, Set.indicator_apply]
    dsimp only [Emp]
    rw [Measure.smul_apply, Measure.finset_sum_apply, hsum,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    simp
  let P (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
    if hn : 1 ≤ n then
      ⟨Emp v n, ⟨by
        rw [hEmp v n Set.univ MeasurableSet.univ]
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        simp [hnR]⟩⟩
    else ⟨Measure.dirac 0, inferInstance⟩
  have hP (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) (hn : 1 ≤ n) :
      (P v n : Measure ℝ) = Emp v n := by simp [P, hn]
  have hIntegral (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) (hn : 1 ≤ n)
      (f : BoundedContinuousFunction ℝ ℝ) :
      (∫ t : ℝ, f t ∂(P v n : Measure ℝ)) = (n : ℝ)⁻¹ * ∑ j : Fin n, f (v n j) := by
    rw [hP v n hn]
    dsimp only [Emp]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_finset_sum_measure]
    · simp [integral_dirac]
    · intro j hj
      exact integrable_dirac (by simp)
  let μ : ProbabilityMeasure ℝ := ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩
  have hAtom (x : ℝ) : (μ : Measure ℝ) {x} = 0 := by
    change Statlib.RandomMatrix.Vocabulary.semicircleMeasure {x} = 0
    unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    exact withDensity_absolutelyContinuous _ _ (NoAtoms.measure_singleton (μ := volume) x)
  have hWeakA : Tendsto (P a) F (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    refine (hConv f).congr' ?_
    filter_upwards [hTail] with n hn
    exact (hIntegral a n hn f).symm
  have hEval (v : (n : ℕ) → Fin n → ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
      ((P v n : Measure ℝ) (Set.Iic x)).toReal = C v n x := by
    rw [hP v n hn, hEmp v n _ measurableSet_Iic, ENNReal.toReal_ofReal (by positivity)]
    exact mul_comm _ _
  have hCdfA (x : ℝ) : Tendsto (fun n => C a n x) F
      (𝓝 (((μ : Measure ℝ) (Set.Iic x)).toReal)) := by
    have hfront : (μ : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
      rw [frontier_Iic]
      exact hAtom x
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeakA hfront
    refine ((ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure ℝ) (Set.Iic x))).tendsto.comp ht).congr' ?_
    filter_upwards [hTail] with n hn
    exact hEval a n hn x
  have hCdfB (x : ℝ) : Tendsto (fun n => C b n x) F
      (𝓝 (((μ : Measure ℝ) (Set.Iic x)).toReal)) := by
    have hd : Tendsto (fun n => |C b n x - C a n x|) F (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hRate
      filter_upwards [hClose] with n hn
      exact hn x
    have hs : Tendsto (fun n => C b n x - C a n x) F (𝓝 (0 : ℝ)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa [Real.dist_eq] using hd
    simpa using hs.add (hCdfA x)
  have hInterval (ν : ProbabilityMeasure ℝ) (l r : ℝ) (hlr : l < r) :
      (ν (Set.Ioc l r) : ℝ) = ((ν : Measure ℝ) (Set.Iic r)).toReal -
        ((ν : Measure ℝ) (Set.Iic l)).toReal := by
    have hsub : Set.Iic l ⊆ Set.Iic r := fun _ hx => le_trans hx hlr.le
    change ((ν : Measure ℝ) (Set.Ioc l r)).toReal = _
    rw [← Set.Iic_diff_Iic, measure_diff hsub measurableSet_Iic.nullMeasurableSet
      (measure_ne_top (ν : Measure ℝ) _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top (ν : Measure ℝ) _)]
  have hWeakB : Tendsto (P b) F (𝓝 μ) := by
    let S : Set (Set ℝ) := {s | ∃ l r : ℝ, l < r ∧ Set.Ioc l r = s}
    have hS : IsPiSystem S := isPiSystem_Ioc (fun x : ℝ => x) (fun x : ℝ => x)
    apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
    · intro s hs
      rcases hs with ⟨l, r, hlr, rfl⟩
      exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨l, r, hx', hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
      obtain ⟨r', hxr', hr'r⟩ := exists_between hx'.2
      exact ⟨Set.Ioc l r', ⟨l, r', hx'.1.trans hxr', rfl⟩, Ioc_mem_nhds hx'.1 hxr',
        fun _ hy => hlu ⟨hy.1, hy.2.trans_lt hr'r⟩⟩
    · intro s hs
      rcases hs with ⟨l, r, hlr, rfl⟩
      apply NNReal.tendsto_coe.mp
      rw [hInterval μ l r hlr]
      refine ((hCdfB r).sub (hCdfB l)).congr' ?_
      filter_upwards [hTail] with n hn
      rw [hInterval (P b n) l r hlr, hEval b n hn r, hEval b n hn l]
  intro f
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeakB f
  refine hc.congr' ?_
  filter_upwards [hTail] with n hn
  rw [hIntegral b n hn f]
  exact congrArg (fun r : ℝ => (n : ℝ)⁻¹ * r) (hReindex n (B n) (hB n) f)
  /- @proof-region region.target-node.session.9d3719107a723980 end -/

end Statlib.Imported

