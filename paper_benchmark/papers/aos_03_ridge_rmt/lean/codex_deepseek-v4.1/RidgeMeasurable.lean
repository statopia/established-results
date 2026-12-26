import RidgeFinite

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace RidgeRMT

abbrev RidgeAux (p n : ℕ) :=
  (Fin p → ℝ) × (Fin n → ℝ) × (Fin p → ℝ) × ℝ

lemma continuous_ridgeDenom_design {p n : ℕ} (lam : ℝ) :
    Continuous (fun D : Fin n → Fin p → ℝ =>
      ridgeDenom (Matrix.of D) lam) := by
  refine continuous_matrix fun i j => ?_
  have hleft : Continuous (fun D : Fin n → Fin p → ℝ =>
      (((Matrix.of D)ᵀ * Matrix.of D : Matrix (Fin p) (Fin p) ℝ) i j)) := by
    have hrewrite : (fun D : Fin n → Fin p → ℝ =>
        (((Matrix.of D)ᵀ * Matrix.of D : Matrix (Fin p) (Fin p) ℝ) i j)) =
        fun D => ∑ k : Fin n, D k i * D k j := by
      funext D
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrewrite]
    fun_prop
  have hright : Continuous (fun _ : Fin n → Fin p → ℝ =>
      ((lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) i j) :=
    continuous_const
  simpa [ridgeDenom, Matrix.add_apply] using hleft.add hright

lemma continuous_ridgeResolvent_design {p n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun D : Fin n → Fin p → ℝ =>
      ridgeResolvent (Matrix.of D) lam) := by
  rw [continuous_iff_continuousAt]
  intro D
  have hden : ContinuousAt (fun E : Fin n → Fin p → ℝ =>
      ridgeDenom (Matrix.of E) lam) D :=
    (continuous_ridgeDenom_design (p := p) (n := n) lam).continuousAt
  have hpos : (ridgeDenom (Matrix.of D) lam).PosDef :=
    ridgeDenom_posDef (Matrix.of D) hlam hn
  have hdet : (ridgeDenom (Matrix.of D) lam).det ≠ 0 := (hpos.det_pos).ne'
  have hinvDet : ContinuousAt Ring.inverse ((ridgeDenom (Matrix.of D) lam).det) := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
      (ridgeDenom (Matrix.of D) lam) :=
    continuousAt_matrix_inv (ridgeDenom (Matrix.of D) lam) hinvDet
  have hcomp : ContinuousAt (fun E : Fin n → Fin p → ℝ =>
      Inv.inv (ridgeDenom (Matrix.of E) lam)) D :=
    ContinuousAt.comp (f := fun E : Fin n → Fin p → ℝ => ridgeDenom (Matrix.of E) lam)
      (x := D) hinv hden
  simpa [ridgeResolvent, Function.comp_def] using hcomp

lemma continuous_ridgeStack_design {p n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun D : Fin n → Fin p → ℝ => ridgeStack (Matrix.of D) lam) := by
  have hR := continuous_ridgeResolvent_design (p := p) (n := n) hn hlam
  refine continuous_matrix fun i q => ?_
  rcases q with j | l
  · have hA : Continuous (fun D : Fin n → Fin p → ℝ =>
        ridgeA (Matrix.of D) lam i j) := by
      simp only [ridgeA, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.mul (hR.matrix_elem i j)
    simpa [ridgeStack] using hA
  · have hB : Continuous (fun D : Fin n → Fin p → ℝ =>
        ridgeB (Matrix.of D) lam i l) := by
      simp only [ridgeB, Matrix.mul_apply]
      refine continuous_finset_sum _ fun k _ => ?_
      exact (hR.matrix_elem i k).mul (continuous_apply_apply l k)
    simpa [ridgeStack] using hB

lemma continuous_bilinVec {β ι κ : Type*} [TopologicalSpace β]
    [Fintype ι] [Fintype κ]
    {B : β → Matrix ι κ ℝ} {x : β → ι → ℝ} {y : β → κ → ℝ}
    (hB : Continuous B) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => bilinVec (B a) (x a) (y a)) := by
  unfold bilinVec
  refine continuous_finset_sum _ fun i _ => ?_
  have hxi : Continuous (fun a => x a i) := (continuous_apply i).comp hx
  refine hxi.mul ?_
  refine continuous_finset_sum _ fun j _ => ?_
  have hBij : Continuous (fun a => B a i j) := hB.matrix_elem i j
  have hyj : Continuous (fun a => y a j) := (continuous_apply j).comp hy
  exact hBij.mul hyj

lemma continuous_ridgeTestError_design {p n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      ridgeTestError (Matrix.of u.1) lam u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := by
  have hstack : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      ridgeStack (Matrix.of u.1) lam) :=
    (continuous_ridgeStack_design (p := p) (n := n) hn hlam).comp continuous_fst
  have hx : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n => u.2.2.2.1) := by
    fun_prop
  have hz : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      Sum.elim u.2.1 u.2.2.1) := by
    refine continuous_pi fun q => ?_
    rcases q with i | j
    · simpa using ((continuous_apply i).comp (by fun_prop :
          Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n => u.2.1)))
    · simpa using ((continuous_apply j).comp (by fun_prop :
          Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n => u.2.2.1)))
  have hbilin : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      bilinVec (ridgeStack (Matrix.of u.1) lam) u.2.2.2.1 (Sum.elim u.2.1 u.2.2.1)) :=
    continuous_bilinVec hstack hx hz
  have heps0 : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n => u.2.2.2.2) := by
    fun_prop
  have hsub : Continuous (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      u.2.2.2.2 - bilinVec (ridgeStack (Matrix.of u.1) lam) u.2.2.2.1
        (Sum.elim u.2.1 u.2.2.1)) := heps0.sub hbilin
  rw [show (fun u : (Fin n → Fin p → ℝ) × RidgeAux p n =>
      ridgeTestError (Matrix.of u.1) lam u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) =
      fun u => u.2.2.2.2 - bilinVec (ridgeStack (Matrix.of u.1) lam) u.2.2.2.1
        (Sum.elim u.2.1 u.2.2.1) by
    funext u
    exact ridgeTestError_eq_sub_bilin (Matrix.of u.1) hlam hn u.2.1 u.2.2.1
      u.2.2.2.1 u.2.2.2.2]
  exact hsub

noncomputable def ridgeErrorSqOfAux {p n : ℕ} (lam : ℝ) :
    (Fin n → Fin p → ℝ) × RidgeAux p n → ℝ :=
  fun u =>
    (ridgeTestError (Matrix.of u.1) lam
      u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) ^ 2

lemma stronglyMeasurable_ridgeErrorSqOfAux {p n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    StronglyMeasurable (ridgeErrorSqOfAux (p := p) (n := n) lam) := by
  exact (continuous_ridgeTestError_design (p := p) (n := n) hn hlam).pow 2 |>.stronglyMeasurable

end RidgeRMT
