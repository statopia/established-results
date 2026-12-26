import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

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
theorem ae_gaussian_first_rows_gram_det_ne_zero_610b460a : ∀ (n p r : ℕ) (hrn : r ≤ n) (hrp : r ≤ p) (s : ℝ≥0) (hs : 0 < s),
    let gamma : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => gaussianReal 0 s))
    ∀ᵐ X ∂gamma,
      let A : LassoDesign r p := Matrix.submatrix X (Fin.castLE hrn) (id : Fin p → Fin p)
      Matrix.det (A * A.transpose) ≠ 0 := by
  /- @proof-region region.target-node.session.2fe38616adff6179 begin -/
  intro n p r hrn hrp s hs
  classical
  let ν := gaussianReal 0 s
  let law (a b : ℕ) : Measure (LassoDesign a b) :=
    Measure.pi (fun _ : Fin a => Measure.pi (fun _ : Fin b => ν))
  letI : NoAtoms ν := noAtoms_gaussianReal hs.ne'
  have hAvoid (c : ℝ) : ∀ᵐ t ∂ν, t ≠ c := by
    rw [ae_iff]
    simp
  have hSplit {E : Type} [MeasurableSpace E] (d : ℕ) (μ : Measure E)
      [IsProbabilityMeasure μ] (q : (Fin (d + 1) → E) → Prop)
      (hq : MeasurableSet {x | q x})
      (h : ∀ᵐ tail ∂Measure.pi (fun _ : Fin d => μ), ∀ᵐ x ∂μ, q (Fin.cons x tail)) :
      ∀ᵐ X ∂Measure.pi (fun _ : Fin (d + 1) => μ), q X := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => E) 0
    let μt := Measure.pi (fun _ : Fin d => μ)
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (d + 1) => μ)) (μ.prod μt) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ) 0
    have hswap : MeasurePreserving (Prod.swap : E × (Fin d → E) → (Fin d → E) × E)
        (μ.prod μt) (μt.prod μ) := ⟨measurable_swap, Measure.prod_swap⟩
    have hprod : ∀ᵐ z ∂μt.prod μ, q (e.symm z.swap) := by
      apply (Measure.ae_prod_iff_ae_ae (hq.preimage (e.symm.measurable.comp measurable_swap))).mpr
      filter_upwards [h] with tail htail
      filter_upwards [htail] with x hx
      change q (e.symm (x, tail))
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero] using hx
    simpa using (hswap.comp he).quasiMeasurePreserving.ae hprod
  have hMinor : ∀ (k a b : ℕ) (ha : k ≤ a) (hb : k ≤ b),
      ∀ᵐ X ∂law a b, (X.submatrix (Fin.castLE ha) (Fin.castLE hb)).det ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb
      filter_upwards with X
      simp
    | succ k ih =>
      intro a b ha hb
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          have ha' : k ≤ a := by omega
          have hb' : k ≤ b := by omega
          have hTail := ih a b ha' hb'
          let M (X : LassoDesign (a + 1) (b + 1)) : LassoDesign (k + 1) (k + 1) :=
            X.submatrix (Fin.castLE ha) (Fin.castLE hb)
          have hM : Continuous M := by
            apply continuous_pi
            intro i
            apply continuous_pi
            intro j
            exact (continuous_apply (Fin.castLE hb j)).comp (continuous_apply (Fin.castLE ha i))
          change ∀ᵐ X ∂law (a + 1) (b + 1), (M X).det ≠ 0
          apply hSplit a (Measure.pi (fun _ : Fin (b + 1) => ν)) (fun X => (M X).det ≠ 0)
          · exact isOpen_ne.measurableSet.preimage hM.matrix_det.measurable
          have hrow : MeasurePreserving (fun x : Fin (b + 1) → ℝ => fun j : Fin b => x j.succ)
              (Measure.pi (fun _ : Fin (b + 1) => ν)) (Measure.pi (fun _ : Fin b => ν)) := by
            have h := measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => ν) 0
            have h' := measurePreserving_snd.comp h
            simpa [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
              Fin.removeNth, Fin.succAbove_zero] using h'
          have hcols : MeasurePreserving (fun Y : LassoDesign a (b + 1) =>
              fun i : Fin a => fun j : Fin b => Y i j.succ) (law a (b + 1)) (law a b) :=
            measurePreserving_pi _ _ (fun _ : Fin a => hrow)
          have hTail' := hcols.quasiMeasurePreserving.ae hTail
          change ∀ᵐ Y ∂law a (b + 1), _
          filter_upwards [hTail'] with Y hY
          have hJoin : Continuous (fun x : Fin (b + 1) → ℝ =>
              (Fin.cons x Y : Fin (a + 1) → Fin (b + 1) → ℝ)) := by
            apply continuous_pi
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa only [Fin.cons_zero] using continuous_id
            · simpa only [Fin.cons_succ] using (continuous_const : Continuous (fun _ : Fin (b + 1) → ℝ => Y j))
          apply hSplit b ν (fun x => (M (Fin.cons x Y)).det ≠ 0)
          · exact isOpen_ne.measurableSet.preimage (hM.comp hJoin).matrix_det.measurable
          filter_upwards with w
          let N (t : ℝ) := M (Fin.cons (Fin.cons t w) Y)
          let Z : LassoDesign a b := fun i j => Y i j.succ
          let D := (Z.submatrix (Fin.castLE ha') (Fin.castLE hb')).det
          let C := ∑ j : Fin k, (-1 : ℝ) ^ j.succ.val * N 0 0 j.succ *
            ((N 0).submatrix Fin.succ j.succ.succAbove).det
          have hSub0 (t : ℝ) : (N t).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
              Z.submatrix (Fin.castLE ha') (Fin.castLE hb') := by
            ext i l
            simp [N, M, Z, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.castLE_succ, Fin.cons_succ]
          have hAff (t : ℝ) : (N t).det = t * D + C := by
            rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hSub0]
            have h00 : N t 0 0 = t := by
              simp [N, M, Matrix.submatrix_apply, Fin.castLE_zero, Fin.cons_zero]
            simp only [Fin.val_zero, pow_zero, one_mul, h00]
            congr 1
          filter_upwards [hAvoid (-C / D)] with t ht
          change (N t).det ≠ 0
          rw [hAff]
          intro hzero
          apply ht
          have hmul : t * D = -C := by linarith
          have hD : D ≠ 0 := hY
          exact (eq_div_iff hD).mpr hmul
  dsimp only
  filter_upwards [hMinor r n p hrn hrp] with X hX
  let A : LassoDesign r p := X.submatrix (Fin.castLE hrn) id
  let B : LassoDesign r r := X.submatrix (Fin.castLE hrn) (Fin.castLE hrp)
  change (A * A.transpose).det ≠ 0
  have hB : Function.Injective B.transpose.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hX
  have hA : Function.Injective A.transpose.mulVec := by
    intro u v huv
    apply hB
    funext j
    exact congrFun huv (Fin.castLE hrp j)
  have hGram : Function.Injective (A * A.transpose).mulVec := by
    change Function.Injective (A * A.transpose).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    have hK := Matrix.ker_mulVecLin_conjTranspose_mul_self A.transpose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hK
    rw [hK]
    exact LinearMap.ker_eq_bot.mpr hA
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hGram))
  /- @proof-region region.target-node.session.2fe38616adff6179 end -/

end

end Statlib.Imported

