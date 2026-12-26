import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_923233887_9e635519_0d78066a

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_lasso_active_columns_injective_0cfcf84f : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p),
    let mu : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
    ∃ G : Set (LassoDesign n p), MeasurableSet G ∧ mu G = 1 ∧
      ∀ (X : LassoDesign n p), X ∈ G →
        ∀ (r : LassoVec n) (lam : ℝ), 0 < lam →
          ∀ (d : LassoVec p),
            (∀ j : Fin p, d j ≠ 0 → |∑ i : Fin n, X i j * r i| = lam) →
            (∀ i : Fin n, (∑ j : Fin p, X i j * d j) = 0) →
            d = 0 := by
  /- @proof-region region.target-node.session.8a166aeb33b4e88b begin -/
  classical
  intro n p hn hp mu
  let row (k : Fin (n + 1)) : Fin k.val → Fin n := Fin.castLE (by omega)
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let minor (k : Fin (n + 1)) (e : Fin k.val ↪ Fin p) (X : LassoDesign n p) :
      Matrix (Fin k.val) (Fin k.val) ℝ := fun i j => X (row k i) (e j)
  let aug (e : Fin (n + 1) ↪ Fin p) (b : Fin (n + 1) → Bool) (X : LassoDesign n p) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => Fin.lastCases 1 (fun t : Fin n => sign (b j) * X t (e j)) i
  let G : Set (LassoDesign n p) := {X |
    (∀ (k : Fin (n + 1)) (e : Fin k.val ↪ Fin p), (minor k e X).det ≠ 0) ∧
    (∀ (e : Fin (n + 1) ↪ Fin p) (b : Fin (n + 1) → Bool), (aug e b X).det ≠ 0)}
  have hMinorC (k : Fin (n + 1)) (e : Fin k.val ↪ Fin p) :
      Continuous (fun X => (minor k e X).det) := by
    apply Continuous.matrix_det
    unfold minor
    fun_prop
  have hAugC (e : Fin (n + 1) ↪ Fin p) (b : Fin (n + 1) → Bool) :
      Continuous (fun X => (aug e b X).det) := by
    apply Continuous.matrix_det
    change Continuous (fun (X : LassoDesign n p) (i j : Fin (n + 1)) =>
      Fin.lastCases (motive := fun _ => ℝ) 1 (fun t : Fin n => sign (b j) * X t (e j)) i)
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact continuous_const
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      fun_prop
  have hSign (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
  have hRow (k : Fin (n + 1)) : Function.Injective (row k) := Fin.castLE_injective _
  have detInterp {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (a : Fin m) (t : ℝ)
      (hRest : ∀ s i j, i ≠ a → A s i j = A 0 i j)
      (hAt : ∀ j, A t a j = (1 - t) * A 0 a j + t * A 1 a j) :
      (A t).det = (1 - t) * (A 0).det + t * (A 1).det := by
    have hu (s : ℝ) : (A 0).updateRow a (A s a) = A s := by
      ext i j
      by_cases hi : i = a
      · subst i; simp [Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply, hi, hRest s i j hi]
    have hv : A t a = (1 - t) • A 0 a + t • A 1 a := funext hAt
    calc
      (A t).det = ((A 0).updateRow a (A t a)).det := by rw [hu]
      _ = (1 - t) * (A 0).det + t * (A 1).det := by
        rw [hv, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          Matrix.det_updateRow_smul, hu, hu]
  have hMinor : ∀ (k : Fin (n + 1)) (e : Fin k.val ↪ Fin p),
      ∀ᵐ X ∂mu, (minor k e X).det ≠ 0 := by
    intro k e
    apply gaussian_matrix_ae_eval_mv_polynomial_ne_zero_9e635519 n p hn _ (hMinorC k e).measurable
    · intro X i j t
      let A (s : ℝ) := minor k e (Function.update X i (Function.update (X i) j s))
      change (A t).det = (1 - t) * (A 0).det + t * (A 1).det
      by_cases h : ∃ a, row k a = i
      · obtain ⟨a, ha⟩ := h
        apply detInterp A a t
        · intro s u v hu
          have hne : row k u ≠ i := fun he => hu (hRow k (he.trans ha.symm))
          simp [A, minor, Function.update_apply, hne]
        · intro v
          by_cases hv : e v = j
          · simp [A, minor, Function.update_apply, ha, hv]
          · simp [A, minor, Function.update_apply, ha, hv]
            ring
      · have he (s : ℝ) : A s = minor k e X := by
          ext u v
          have hne : row k u ≠ i := fun he => h ⟨u, he⟩
          simp [A, minor, Function.update_apply, hne]
        rw [he, he, he]
        ring
    · let X₀ : LassoDesign n p := fun i j =>
        if h : ∃ a, row k a = i then (if e (Classical.choose h) = j then 1 else 0) else 0
      refine ⟨X₀, ?_⟩
      have he : minor k e X₀ = 1 := by
        ext i j
        have h : ∃ a, row k a = row k i := ⟨i, rfl⟩
        have hc : Classical.choose h = i := hRow k (Classical.choose_spec h)
        simp [minor, X₀, h, hc, Matrix.one_apply, e.injective.eq_iff]
      rw [he, Matrix.det_one]
      norm_num
  have hAug : ∀ (e : Fin (n + 1) ↪ Fin p) (b : Fin (n + 1) → Bool),
      ∀ᵐ X ∂mu, (aug e b X).det ≠ 0 := by
    intro e b
    apply gaussian_matrix_ae_eval_mv_polynomial_ne_zero_9e635519 n p hn _ (hAugC e b).measurable
    · intro X i j t
      let A (s : ℝ) := aug e b (Function.update X i (Function.update (X i) j s))
      change (A t).det = (1 - t) * (A 0).det + t * (A 1).det
      apply detInterp A i.castSucc t
      · intro s u v hu
        induction u using Fin.lastCases with
        | last => simp [A, aug]
        | cast z =>
          have hz : z ≠ i := fun h => hu (congrArg Fin.castSucc h)
          simp [A, aug, Function.update_apply, hz]
      · intro v
        by_cases hv : e v = j
        · simp [A, aug, Function.update_apply, hv]
          ring
        · simp [A, aug, Function.update_apply, hv]
          ring
    · let X₀ : LassoDesign n p := fun i j => if e i.castSucc = j then sign (b i.castSucc) else 0
      let A := aug e b X₀
      have ht (i : Fin n) : A i.castSucc (Fin.last n) = 0 := by
        have hne : i.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last i)
        simp [A, aug, X₀, e.injective.eq_iff, hne]
      have hb : A (Fin.last n) (Fin.last n) = 1 := by simp [A, aug]
      have hId : A.submatrix Fin.castSucc Fin.castSucc = 1 := by
        ext i j
        by_cases hij : i = j
        · subst j; simp [A, aug, X₀, hSign]
        · simp [A, aug, X₀, hij]
      refine ⟨X₀, ?_⟩
      change A.det ≠ 0
      rw [Matrix.det_succ_column A (Fin.last n), Fin.sum_univ_castSucc]
      simp [ht, hb, Fin.succAbove_last, hId, Matrix.det_one]
  have hG : MeasurableSet G := by
    have hEq : G = (⋂ k, ⋂ e, {X | (minor k e X).det ≠ 0}) ∩
        (⋂ e, ⋂ b, {X | (aug e b X).det ≠ 0}) := by
      ext X
      simp [G]
    rw [hEq]
    refine (MeasurableSet.iInter fun k => MeasurableSet.iInter fun e => ?_).inter
      (MeasurableSet.iInter fun e => MeasurableSet.iInter fun b => ?_)
    · exact ((hMinorC k e).measurable (by measurability : MeasurableSet ({0} : Set ℝ))).compl
    · exact ((hAugC e b).measurable (by measurability : MeasurableSet ({0} : Set ℝ))).compl
  refine ⟨G, hG, ?_, ?_⟩
  · have h1 : ∀ᵐ X ∂mu, ∀ k e, (minor k e X).det ≠ 0 :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr (hMinor k)
    have h2 : ∀ᵐ X ∂mu, ∀ e b, (aug e b X).det ≠ 0 :=
      ae_all_iff.mpr fun e => ae_all_iff.mpr (hAug e)
    have hAE : ∀ᵐ X ∂mu, X ∈ G := h1.and h2
    have hNull : mu Gᶜ = 0 := ae_iff.mp hAE
    haveI : IsProbabilityMeasure mu := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹))))
      apply Measure.pi.instIsProbabilityMeasure
    simpa [hNull] using (measure_add_measure_compl (μ := mu) hG)
  · intro X hX r lam hlam d hd hker
    change (∀ (k : Fin (n + 1)) (e : Fin k.val ↪ Fin p), (minor k e X).det ≠ 0) ∧
      (∀ (e : Fin (n + 1) ↪ Fin p) (b : Fin (n + 1) → Bool), (aug e b X).det ≠ 0) at hX
    let S := {j : Fin p // d j ≠ 0}
    let E := Fintype.equivFin S
    let inc : S ↪ Fin p := ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : Fintype.card S ≤ n := by
      by_contra! hgt
      let c : Fin (n + 1) ↪ Fin (Fintype.card S) :=
        ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
      let e := c.trans (E.symm.toEmbedding.trans inc)
      let corr (j : Fin p) := ∑ i : Fin n, X i j * r i
      let b (j : Fin (n + 1)) : Bool := decide (0 ≤ corr (e j))
      have hc (j : Fin (n + 1)) : sign (b j) * corr (e j) = lam := by
        have hnz : d (e j) ≠ 0 := (E.symm (c j)).property
        have ha : |corr (e j)| = lam := hd (e j) hnz
        by_cases h : 0 ≤ corr (e j)
        · simpa [sign, b, h, abs_of_nonneg h] using ha
        · simpa [sign, b, h, abs_of_neg (lt_of_not_ge h)] using ha
      let v : Fin (n + 1) → ℝ := Fin.lastCases (-lam) r
      have hv : Matrix.vecMul v (aug e b X) = 0 := by
        funext j
        change (∑ i, v i * aug e b X i j) = 0
        rw [Fin.sum_univ_castSucc]
        have hs : (∑ i : Fin n, r i * (sign (b j) * X i (e j))) = sign (b j) * corr (e j) := by
          unfold corr
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        simp only [v, aug, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one, hs, hc,
          add_neg_cancel]
      have hz := Matrix.eq_zero_of_vecMul_eq_zero (hX.2 e b) hv
      have hzlast : -lam = 0 := by simpa [v] using congrFun hz (Fin.last n)
      linarith
    let k : Fin (n + 1) := ⟨Fintype.card S, by omega⟩
    let e : Fin k.val ↪ Fin p := E.symm.toEmbedding.trans inc
    have hds : (minor k e X).mulVec (fun j => d (e j)) = 0 := by
      funext i
      change (∑ j : Fin k.val, X (row k i) (e j) * d (e j)) = 0
      let f (j : Fin p) := X (row k i) j * d j
      calc
        (∑ j : Fin k.val, f (e j)) = ∑ j : S, f j.val :=
          Equiv.sum_comp E.symm (fun j : S => f j.val)
        _ = ∑ j ∈ Finset.univ.filter (fun j => d j ≠ 0), f j := by
          symm
          apply Finset.sum_subtype
          intro j
          simp
        _ = ∑ j : Fin p, f j := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hh : d j = 0 <;> simp [f, hh]
        _ = 0 := hker (row k i)
    have hz := Matrix.eq_zero_of_mulVec_eq_zero (hX.1 k e) hds
    funext j
    change d j = 0
    by_contra hj
    have hzero : d (e (E (⟨j, hj⟩ : S))) = 0 := congrFun hz (E (⟨j, hj⟩ : S))
    have he : e (E (⟨j, hj⟩ : S)) = j := by
      change (E.symm (E (⟨j, hj⟩ : S))).val = j
      simp
    exact hj (he ▸ hzero)
  /- @proof-region region.target-node.session.8a166aeb33b4e88b end -/

end

end Statlib.Imported

