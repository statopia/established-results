import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3957424045_056a3520_0d572960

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
theorem gaussian_deleted_columns_score_band_c17d4ed6 : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (prior : Measure ℝ) (hPrior : IsProbabilityMeasure prior)
    (s : ℝ≥0) (hs : 0 < s) (H : Finset (Fin p)) (hH : H.Nonempty)
    (M c D ell w : ℝ) (hM : 0 < M) (hc : 0 < c) (hD : 0 < D)
    (hEll : 0 < ell) (hwPos : 0 < w) (hwLt : w < 1)
    (hCap : (H.card : ℝ) * M ^ 2 ≤ (n : ℝ) * (s : ℝ) ^ 2)
    (hRatio : (n : ℝ) / (p : ℝ) ≤ D)
    (R : LassoDesign n p × LassoVec n → LassoVec n)
    (hR : Measurable R)
    (hRInvariant : ∀ (y : LassoVec n) (X X' : LassoDesign n p),
      (∀ (i : Fin n) (j : Fin p), j ∉ H → X i j = X' i j) →
      R (X, y) = R (X', y)),
    let mu := lassoWorkingLaw n p prior s
    let B : Set (LassoSample n p) := {sample : LassoSample n p |
      let u := R (sample.1, lassoResponse sample)
      c * Real.sqrt (p : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ∧
        ∀ j : Fin p, j ∈ H →
          let score := |∑ i : Fin n, sample.1 i j * u i|
          |sample.2.1 j| ≤ M ∧ (1 - w) * ell ≤ score ∧ score ≤ ell}
    MeasurableSet B ∧
      mu.real B ≤ (2 * ell * w * Real.sqrt (D / (Real.pi * c ^ 2))) ^ H.card := by
  /- @proof-region region.target-node.session.c9b917597628e140 begin -/
  classical
  intro n p hn hp prior hPrior s hs H hH M c D ell w hM hc hD hEll hwPos hwLt
    hCap hRatio R hR hRInvariant
  dsimp only
  let u : LassoSample n p → LassoVec n := fun a => R (a.1, lassoResponse a)
  let score : Fin p → LassoSample n p → ℝ :=
    fun j a => |∑ i : Fin n, a.1 i j * u a i|
  let B : Set (LassoSample n p) := {a |
    c * Real.sqrt (p : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (u a)‖ ∧
      ∀ j : Fin p, j ∈ H → |a.2.1 j| ≤ M ∧
        (1 - w) * ell ≤ score j a ∧ score j a ≤ ell}
  change MeasurableSet B ∧ (lassoWorkingLaw n p prior s).real B ≤ _
  have hResp : Continuous (lassoResponse (n := n) (p := p)) := by
    unfold lassoResponse
    fun_prop
  have hu : Measurable u := hR.comp (measurable_fst.prodMk hResp.measurable)
  have hscore (j : Fin p) : Measurable (score j) := by
    unfold score
    fun_prop
  have hB : MeasurableSet B := by
    have huNorm : Measurable (fun a => ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (u a)‖) := by
      fun_prop
    have hEq : B = ({a | c * Real.sqrt (p : ℝ) ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (u a)‖} ∩
        ⋂ j : Fin p, ⋂ _ : j ∈ H, {a | |a.2.1 j| ≤ M ∧
          (1 - w) * ell ≤ score j a ∧ score j a ≤ ell}) := by
      ext a
      simp only [B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [hEq]
    refine (measurableSet_le measurable_const huNorm).inter ?_
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have hb : Measurable (fun a : LassoSample n p => |a.2.1 j|) := by fun_prop
    exact (measurableSet_le hb measurable_const).inter
      ((measurableSet_le measurable_const (hscore j)).inter
        (measurableSet_le (hscore j) measurable_const))
  refine ⟨hB, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let v : ℝ≥0 := (n : ℝ≥0)⁻¹
  let G (r : ℝ≥0) : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 r)
  let P : Measure (Fin p → LassoVec n) := Measure.pi (fun _ : Fin p => G v)
  let Prior : Measure (LassoVec p) := Measure.pi (fun _ : Fin p => prior)
  let kappa : ℝ := c * Real.sqrt (p : ℝ)
  let C : ENNReal := ENNReal.ofReal (2 * ell * w / (kappa * Real.sqrt (Real.pi * (v : ℝ))))
  have hvR : (v : ℝ) = (n : ℝ)⁻¹ := by simp [v]
  have hv : 0 < v := by
    change 0 < ((n : ℝ≥0)⁻¹)
    positivity
  have hkappa : 0 < kappa := by dsimp [kappa]; positivity
  have hCoeff (b : ℝ) (hb : |b| ≤ M) (r : ℝ≥0) (hr : s ^ 2 ≤ r) :
      b ^ 2 * (v : ℝ) ≤ (r : ℝ) := by
    have hcardN : 1 ≤ H.card := hH.card_pos
    have hcard : (1 : ℝ) ≤ H.card := by exact_mod_cast hcardN
    have hM2 : M ^ 2 ≤ (n : ℝ) * (s : ℝ) ^ 2 :=
      (le_mul_of_one_le_left (sq_nonneg M) hcard).trans hCap
    have hb2 : b ^ 2 ≤ M ^ 2 := by
      nlinarith [abs_nonneg b, sq_abs b, mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ M + |b| by positivity)]
    have hs2 : (s : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
    rw [hvR, ← div_eq_mul_inv, div_le_iff₀ hnR]
    exact (hb2.trans hM2).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hs2 hnR.le)
  have hConst : 2 * ell * w / (kappa * Real.sqrt (Real.pi * (v : ℝ))) ≤
      2 * ell * w * Real.sqrt (D / (Real.pi * c ^ 2)) := by
    have hden : 0 < kappa * Real.sqrt (Real.pi * (v : ℝ)) := by positivity
    have hsq : (kappa * Real.sqrt (Real.pi * (v : ℝ))) ^ 2 =
        c ^ 2 * (p : ℝ) * (Real.pi * (n : ℝ)⁻¹) := by
      dsimp [kappa]
      rw [hvR, mul_pow, mul_pow, Real.sq_sqrt hpR.le, Real.sq_sqrt (by positivity)]
    have hbase : (kappa * Real.sqrt (Real.pi * (v : ℝ)))⁻¹ =
        Real.sqrt (((n : ℝ) / (p : ℝ)) / (Real.pi * c ^ 2)) := by
      calc
        _ = Real.sqrt (((kappa * Real.sqrt (Real.pi * (v : ℝ)))⁻¹) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hden)]
        _ = _ := by
          rw [inv_pow, hsq]
          congr 1
          field_simp
          <;> ring
    rw [div_eq_mul_inv, hbase]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hRatio (by positivity))) (by positivity)
  have hG (r : ℝ≥0) : IsProbabilityMeasure (G r) := by
    dsimp [G]
    infer_instance
  have hP : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hPriorPi : IsProbabilityMeasure Prior := by
    dsimp [Prior]
    infer_instance
  let zeroH (X : Fin p → LassoVec n) : LassoDesign n p :=
    fun i j => if j ∈ H then 0 else X j i
  let outside := (Finset.univ : Finset (Fin p)).filter (fun j => j ∉ H)
  let shift (b : LassoVec p) (K : Finset (Fin p)) (X : Fin p → LassoVec n) : LassoVec n :=
    fun i => (∑ j ∈ outside, X j i * b j) + ∑ j ∈ K, X j i * b j
  let fit (b : LassoVec p) (K : Finset (Fin p))
      (a : (Fin p → LassoVec n) × LassoVec n) : LassoVec n :=
    R (zeroH a.1, fun i => shift b K a.1 i + a.2 i)
  let band (x f : LassoVec n) : Prop :=
    (1 - w) * ell ≤ |∑ i : Fin n, x i * f i| ∧ |∑ i : Fin n, x i * f i| ≤ ell
  let A (b : LassoVec p) (K : Finset (Fin p)) : Set ((Fin p → LassoVec n) × LassoVec n) :=
    {a | kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b K a)‖ ∧
      ∀ j ∈ K, band (a.1 j) (fit b K a)}
  have hA (b : LassoVec p) (K : Finset (Fin p)) : MeasurableSet (A b K) := by
    have hfit : Measurable (fit b K) := by
      unfold fit
      apply hR.comp
      refine Measurable.prodMk ?_ ?_
      · unfold zeroH
        apply measurable_pi_lambda
        intro i
        apply measurable_pi_lambda
        intro j
        by_cases hj : j ∈ H <;> simp only [hj, if_true, if_false] <;> fun_prop
      · unfold shift
        fun_prop
    have hfn : Measurable (fun a => ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b K a)‖) := by
      fun_prop
    have hAn : MeasurableSet {a | kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b K a)‖} :=
      measurableSet_le measurable_const hfn
    have hAb (j : Fin p) : MeasurableSet {a : (Fin p → LassoVec n) × LassoVec n |
        band (a.1 j) (fit b K a)} := by
      have hsc : Measurable (fun a : (Fin p → LassoVec n) × LassoVec n =>
          |∑ i : Fin n, a.1 j i * fit b K a i|) := by fun_prop
      exact (measurableSet_le measurable_const hsc).inter (measurableSet_le hsc measurable_const)
    have heq : A b K = {a | kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b K a)‖} ∩
        ⋂ j : Fin p, ⋂ _ : j ∈ K, {a | band (a.1 j) (fit b K a)} := by
      ext a
      simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [heq]
    exact hAn.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hAb j)
  letI (r : ℝ≥0) : IsProbabilityMeasure (G r) := hG r
  have hUpdate (j : Fin p) : MeasurePreserving
      (fun a : (Fin p → LassoVec n) × LassoVec n => Function.update a.1 j a.2)
      (P.prod (G v)) P := by
    have hm : Measurable (fun a : (Fin p → LassoVec n) × LassoVec n =>
        Function.update a.1 j a.2) := by
      apply measurable_pi_lambda
      intro k
      by_cases h : k = j
      · subst k
        simpa only [Function.update_self] using
          (measurable_snd : Measurable (Prod.snd : (Fin p → LassoVec n) × LassoVec n → LassoVec n))
      · simp only [Function.update_of_ne h]
        fun_prop
    refine ⟨hm, ?_⟩
    symm
    change Measure.pi (fun _ : Fin p => G v) = _
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hm (by exact MeasurableSet.pi Set.countable_univ (fun i _ => hS i))]
    let Sj : Fin p → Set (LassoVec n) := fun k => if k = j then Set.univ else S k
    have hpre : (fun a : (Fin p → LassoVec n) × LassoVec n =>
        Function.update a.1 j a.2) ⁻¹' (Set.univ.pi S) = (Set.univ.pi Sj) ×ˢ S j := by
      ext a
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro ha
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = j
          · simp [Sj, hk]
          · simpa [Sj, hk, Function.update_of_ne hk] using ha k
        · simpa only [Function.update_self] using ha j
      · rintro ⟨ha, haj⟩ k
        by_cases hk : k = j
        · subst k
          simpa only [Function.update_self] using haj
        · simpa [Sj, hk, Function.update_of_ne hk] using ha k
    rw [hpre, Measure.prod_prod]
    change (Measure.pi (fun _ : Fin p => G v)) (Set.univ.pi Sj) * G v (S j) = _
    rw [Measure.pi_pi]
    have hprod : (∏ k : Fin p, G v (Sj k)) =
        ∏ k ∈ (Finset.univ : Finset (Fin p)).erase j, G v (S k) := by
      rw [← Finset.prod_erase_mul Finset.univ (fun k => G v (Sj k)) (Finset.mem_univ j)]
      simp only [Sj, if_pos rfl, measure_univ, mul_one]
      apply Finset.prod_congr rfl
      intro k hk
      simp [(Finset.mem_erase.mp hk).1]
    rw [hprod, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hSplit (j : Fin p) (r : ℝ≥0) (S : Set ((Fin p → LassoVec n) × LassoVec n))
      (hS : MeasurableSet S) : (P.prod (G r)) S =
        ∫⁻ X, ((G v).prod (G r)) {xz | (Function.update X j xz.1, xz.2) ∈ S} ∂P := by
    let g : (Fin p → LassoVec n) × (LassoVec n × LassoVec n) →
        (Fin p → LassoVec n) × LassoVec n :=
      fun a => (Function.update a.1 j a.2.1, a.2.2)
    have hg : MeasurePreserving g (P.prod ((G v).prod (G r))) (P.prod (G r)) := by
      have hassoc := measurePreserving_prodAssoc P (G v) (G r)
      have hinv := MeasurableEquiv.measurePreserving_symm (μ := (P.prod (G v)).prod (G r))
        MeasurableEquiv.prodAssoc
      rw [hassoc.map_eq] at hinv
      exact ((hUpdate j).prod (MeasurePreserving.id (G r))).comp hinv
    rw [← hg.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hg.measurable hS)]
    rfl
  have hIter (b : LassoVec p) (hb : ∀ j ∈ H, |b j| ≤ M)
      (K : Finset (Fin p)) (hKH : K ⊆ H) (r : ℝ≥0) (hr : s ^ 2 ≤ r) :
      (P.prod (G r)) (A b K) ≤ C ^ K.card := by
    induction K using Finset.induction_on generalizing r with
    | empty => simpa using (measure_mono (Set.subset_univ (A b ∅)) :
        (P.prod (G r)) (A b ∅) ≤ (P.prod (G r)) Set.univ)
    | @insert j K hjK ih =>
      have hjH : j ∈ H := hKH (Finset.mem_insert_self j K)
      have hKH' : K ⊆ H := fun k hk => hKH (Finset.mem_insert_of_mem hk)
      have hr0 : 0 < r := (pow_pos hs _).trans_le hr
      let r' : ℝ≥0 := r + Real.toNNReal (b j ^ 2) * v
      have hr' : s ^ 2 ≤ r' := hr.trans (le_add_of_nonneg_right (by positivity))
      have hstep (X : Fin p → LassoVec n) :
          ((G v).prod (G r)) {xz | (Function.update X j xz.1, xz.2) ∈ A b (insert j K)} ≤
            C * G r' (Prod.mk X ⁻¹' A b K) := by
        let f : LassoVec n → LassoVec n := fun t => fit b K (X, t)
        let E : Set (LassoVec n) := Prod.mk X ⁻¹' A b K
        let T (xz : LassoVec n × LassoVec n) : LassoVec n := fun i => b j * xz.1 i + xz.2 i
        have hf : Measurable f := by
          change Measurable (fun t : LassoVec n => R (zeroH X, fun i => shift b K X i + t i))
          exact hR.comp (measurable_const.prodMk (by fun_prop))
        have hE : MeasurableSet E := (hA b K).preimage (by fun_prop)
        have hNorm (t : LassoVec n) (ht : t ∈ E) : kappa ≤ Real.sqrt (∑ i : Fin n, (f t i) ^ 2) := by
          have ht' : (X, t) ∈ A b K := ht
          have hn' := ht'.1
          change kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (f t)‖ at hn'
          simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using hn'
        have hFit (xz : LassoVec n × LassoVec n) :
            fit b (insert j K) (Function.update X j xz.1, xz.2) = f (T xz) := by
          unfold fit f
          congr 1
          apply Prod.ext
          · funext i k
            by_cases hkH : k ∈ H
            · simp [zeroH, hkH]
            · have hkj : k ≠ j := fun he => hkH (he ▸ hjH)
              simp [zeroH, hkH, Function.update_of_ne hkj]
          · funext i
            simp only [shift, Finset.sum_insert hjK, Function.update_self, T]
            have hOut : (∑ k ∈ outside, Function.update X j xz.1 k i * b k) =
                ∑ k ∈ outside, X k i * b k := by
              apply Finset.sum_congr rfl
              intro k hk
              have hkH : k ∉ H := (Finset.mem_filter.mp hk).2
              rw [Function.update_of_ne (show k ≠ j from fun he => hkH (he ▸ hjH))]
            have hIn : (∑ k ∈ K, Function.update X j xz.1 k i * b k) =
                ∑ k ∈ K, X k i * b k := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Function.update_of_ne (show k ≠ j from fun he => hjK (he ▸ hk))]
            rw [hOut, hIn]
            ring
        have hEvent : {xz : LassoVec n × LassoVec n |
            (Function.update X j xz.1, xz.2) ∈ A b (insert j K)} =
            {xz | T xz ∈ E ∧ band xz.1 (f (T xz))} := by
          ext xz
          simp only [Set.mem_setOf_eq, A, hFit, Finset.mem_insert, E, Set.mem_preimage]
          change (kappa ≤ _ ∧ (∀ k, k = j ∨ k ∈ K → band (Function.update X j xz.1 k) (f (T xz)))) ↔
            (kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (f (T xz))‖ ∧
              (∀ k ∈ K, band (X k) (f (T xz)))) ∧ band xz.1 (f (T xz))
          constructor
          · rintro ⟨hnorm, hall⟩
            refine ⟨⟨hnorm, fun k hk => ?_⟩, ?_⟩
            · have hkj : k ≠ j := fun he => hjK (he ▸ hk)
              simpa only [Function.update_of_ne hkj] using hall k (Or.inr hk)
            · simpa only [Function.update_self] using hall j (Or.inl rfl)
          · rintro ⟨⟨hnorm, hall⟩, hj⟩
            refine ⟨hnorm, fun k hk => ?_⟩
            rcases hk with rfl | hk
            · simpa only [Function.update_self] using hj
            · have hkj : k ≠ j := fun he => hjK (he ▸ hk)
              simpa only [Function.update_of_ne hkj] using hall k hk
        rw [hEvent]
        exact (gaussian_column_elimination_056a3520 n hn v r hv hr0 (b j)
          (hCoeff (b j) (hb j hjH) r hr) kappa ell w hkappa hEll hwPos hwLt f hf E hE hNorm).2
      rw [hSplit j r _ (hA b (insert j K)), Finset.card_insert_of_notMem hjK, pow_succ']
      calc
        _ ≤ ∫⁻ X, C * G r' (Prod.mk X ⁻¹' A b K) ∂P := lintegral_mono hstep
        _ = C * (P.prod (G r')) (A b K) := by
          rw [lintegral_const_mul C (measurable_measure_prodMk_left (hA b K)), Measure.prod_apply (hA b K)]
        _ ≤ C * C ^ K.card := mul_le_mul_left' (ih hKH' r' hr') C
  let Row : Measure (LassoDesign n p) :=
    Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => gaussianReal 0 v))
  let Q : Measure ((Fin n × Fin p) → ℝ) := Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 v)
  let fromRow : LassoDesign n p → ((Fin n × Fin p) → ℝ) := fun X ij => X ij.1 ij.2
  let fromCol : (Fin p → LassoVec n) → ((Fin n × Fin p) → ℝ) := fun X ij => X ij.2 ij.1
  let toCol : ((Fin n × Fin p) → ℝ) → (Fin p → LassoVec n) := fun X j i => X (i,j)
  have hmRow : Measurable fromRow := by unfold fromRow; fun_prop
  have hmCol : Measurable fromCol := by unfold fromCol; fun_prop
  have hmToCol : Measurable toCol := by unfold toCol; fun_prop
  have hRow : Measure.map fromRow Row = Q := by
    symm
    unfold Q
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hmRow (MeasurableSet.pi Set.countable_univ (fun ij _ => hS ij))]
    have heq : fromRow ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun i => Set.univ.pi (fun j => S (i,j))) := by
      apply Set.ext
      intro X
      change (∀ ij : Fin n × Fin p, ij ∈ Set.univ → X ij.1 ij.2 ∈ S ij) ↔
        (∀ i : Fin n, i ∈ Set.univ → ∀ j : Fin p, j ∈ Set.univ → X i j ∈ S (i,j))
      simp only [Set.mem_univ, true_implies, Prod.forall]
    rw [heq]
    change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => gaussianReal 0 v)))
        (Set.univ.pi (fun i => Set.univ.pi (fun j => S (i,j)))) = _
    simp only [Measure.pi_pi]
    rw [← Finset.prod_product Finset.univ Finset.univ (fun ij : Fin n × Fin p => gaussianReal 0 v (S ij)),
      Finset.univ_product_univ]
  have hCol : Measure.map fromCol P = Q := by
    symm
    unfold Q
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hmCol (MeasurableSet.pi Set.countable_univ (fun ij _ => hS ij))]
    have heq : fromCol ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun j => Set.univ.pi (fun i => S (i,j))) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, fromCol, Prod.forall]
      exact ⟨fun h j i => h i j, fun h i j => h j i⟩
    rw [heq]
    unfold P G
    simp only [Measure.pi_pi]
    rw [Finset.prod_comm,
      ← Finset.prod_product Finset.univ Finset.univ (fun ij : Fin n × Fin p => gaussianReal 0 v (S ij)),
      Finset.univ_product_univ]
  have hTranspose : MeasurePreserving (fun (X : LassoDesign n p) j i => X i j) Row P := by
    have hPmap : Measure.map toCol Q = P := by
      rw [← hCol, Measure.map_map hmToCol hmCol]
      change Measure.map id P = P
      simp
    have h := (⟨hmToCol, hPmap⟩ : MeasurePreserving toCol Q P).comp
      (⟨hmRow, hRow⟩ : MeasurePreserving fromRow Row Q)
    exact h
  have hRowProb : IsProbabilityMeasure Row := by
    constructor
    simpa using hTranspose.measure_preimage MeasurableSet.univ.nullMeasurableSet
  let Z := G (s ^ 2)
  let g : LassoSample n p → LassoVec p × ((Fin p → LassoVec n) × LassoVec n) :=
    fun a => (a.2.1, (fun j i => a.1 i j, a.2.2))
  have hg : MeasurePreserving g (lassoWorkingLaw n p prior s) (Prior.prod (P.prod Z)) := by
    have hAssoc := measurePreserving_prodAssoc Row Prior Z
    have hInv := MeasurableEquiv.measurePreserving_symm (μ := (Row.prod Prior).prod Z)
      MeasurableEquiv.prodAssoc
    rw [hAssoc.map_eq] at hInv
    have hSwap : MeasurePreserving Prod.swap (Row.prod Prior) (Prior.prod Row) :=
      ⟨by fun_prop, Measure.prod_swap⟩
    exact ((MeasurePreserving.id Prior).prod (hTranspose.prod (MeasurePreserving.id Z))).comp
      ((measurePreserving_prodAssoc Prior Row Z).comp ((hSwap.prod (MeasurePreserving.id Z)).comp hInv))
  let gInv : LassoVec p × ((Fin p → LassoVec n) × LassoVec n) → LassoSample n p :=
    fun a => (fun i j => a.2.1 j i, (a.1, a.2.2))
  let B' := gInv ⁻¹' B
  have hB' : MeasurableSet B' := hB.preimage (by unfold gInv; fun_prop)
  have hMeasure : (lassoWorkingLaw n p prior s) B = (Prior.prod (P.prod Z)) B' :=
    hg.measure_preimage hB'.nullMeasurableSet
  have hOutsideDisj : Disjoint outside H := by
    rw [Finset.disjoint_left]
    intro j hjout hjH
    exact (Finset.mem_filter.mp hjout).2 hjH
  have hOutsideUnion : outside ∪ H = Finset.univ := by
    ext j
    by_cases hj : j ∈ H <;> simp [outside, hj]
  have hSection (b : LassoVec p) : Prod.mk b ⁻¹' B' =
      {a | (∀ j ∈ H, |b j| ≤ M) ∧ a ∈ A b H} := by
    ext a
    have hResponse : lassoResponse (gInv (b, a)) = fun i => shift b H a.1 i + a.2 i := by
      funext i
      change (∑ j : Fin p, a.1 j i * b j) + a.2 i =
        ((∑ j ∈ outside, a.1 j i * b j) + ∑ j ∈ H, a.1 j i * b j) + a.2 i
      rw [← Finset.sum_union hOutsideDisj, hOutsideUnion]
    have hFit : u (gInv (b, a)) = fit b H a := by
      change R ((fun i j => a.1 j i), lassoResponse (gInv (b,a))) = _
      rw [hResponse]
      apply hRInvariant
      intro i j hj
      simp [zeroH, hj]
    change (gInv (b,a) ∈ B) ↔ ((∀ j ∈ H, |b j| ≤ M) ∧ a ∈ A b H)
    simp only [B, A, Set.mem_setOf_eq, score, hFit]
    change (kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b H a)‖ ∧
      ∀ j ∈ H, |b j| ≤ M ∧ band (a.1 j) (fit b H a)) ↔
        (∀ j ∈ H, |b j| ≤ M) ∧ kappa ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fit b H a)‖ ∧
          ∀ j ∈ H, band (a.1 j) (fit b H a)
    exact ⟨fun ⟨hf, hb⟩ => ⟨fun j hj => (hb j hj).1, hf, fun j hj => (hb j hj).2⟩,
      fun ⟨hb, hf, htest⟩ => ⟨hf, fun j hj => ⟨hb j hj, htest j hj⟩⟩⟩
  have hBound : (lassoWorkingLaw n p prior s) B ≤ C ^ H.card := by
    rw [hMeasure, Measure.prod_apply hB']
    calc
      _ ≤ ∫⁻ _ : LassoVec p, C ^ H.card ∂Prior := by
        apply lintegral_mono
        intro b
        change (P.prod Z) (Prod.mk b ⁻¹' B') ≤ C ^ H.card
        rw [hSection b]
        by_cases hb : ∀ j ∈ H, |b j| ≤ M
        · have heq : {a | (∀ j ∈ H, |b j| ≤ M) ∧ a ∈ A b H} = A b H := by
            apply Set.ext
            intro a
            exact ⟨fun ha => ha.2, fun ha => ⟨hb, ha⟩⟩
          rw [heq]
          exact hIter b hb H (fun _ h => h) (s ^ 2) le_rfl
        · simp [hb]
      _ = C ^ H.card := by simp
  let L : ℝ := 2 * ell * w * Real.sqrt (D / (Real.pi * c ^ 2))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hFinal : (lassoWorkingLaw n p prior s) B ≤ ENNReal.ofReal (L ^ H.card) := by
    rw [ENNReal.ofReal_pow hL]
    exact hBound.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hConst) _)
  change ((lassoWorkingLaw n p prior s) B).toReal ≤ L ^ H.card
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hL _)] using ENNReal.toReal_mono (by simp) hFinal
  /- @proof-region region.target-node.session.c9b917597628e140 end -/

end

end Statlib.Imported

