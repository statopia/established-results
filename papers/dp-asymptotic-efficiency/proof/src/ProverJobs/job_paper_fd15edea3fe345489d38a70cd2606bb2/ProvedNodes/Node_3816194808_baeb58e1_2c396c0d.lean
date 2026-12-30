import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem partition_residual_covariance_psd_baeb58e1 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 P0)
    (hcenter : ∀ j : Fin p, (∫ x, score x j ∂P0) = 0)
    (hFisher : (fisher P0 score).PosDef)
    (part : PositivePartition P0),
    let pi : Fin part.size → ℝ := cellProb part
    let B : Matrix (Fin part.size) (Fin p) ℝ :=
      fun i j => ∫ x in part.label ⁻¹' {i}, score x j ∂P0
    let S : Matrix (Fin part.size) (Fin part.size) ℝ :=
      Matrix.diagonal pi - Matrix.vecMulVec pi pi
    let C : Matrix (Fin part.size) (Fin part.size) ℝ :=
      S - B * (fisher P0 score)⁻¹ * B.transpose
    (∑ i : Fin part.size, pi i) = 1 ∧
      (∀ j : Fin p, (∑ i : Fin part.size, B i j) = 0) ∧
      C.PosSemidef := by
  /- @proof-region region.target-node.session.a2e1cc8ff6d7d8b4 begin -/
  classical
  intro X _ p P0 _ score hscore hscoreL2 hcenter hFisher part pi B S C
  let A : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
  have hA (i : Fin part.size) : MeasurableSet (A i) := by
    exact part.measurable_label (measurableSet_singleton i)
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hi : part.label x = i := hx
    have hj : part.label x = j := hy
    exact hij (hi.symm.trans hj)
  have hAu : (⋃ i, A i) = Set.univ := by
    ext x
    exact iff_of_true (Set.mem_iUnion.mpr ⟨part.label x, rfl⟩) (Set.mem_univ x)
  have hcoord (j : Fin p) : MemLp (fun x => score x j) 2 P0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hscoreL2
  have hsum (f : X → ℝ) (hf : Integrable f P0) :
      (∑ i, ∫ x in A i, f x ∂P0) = ∫ x, f x ∂P0 := by
    rw [← integral_iUnion_fintype hA hAd (fun i => hf.integrableOn), hAu]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simpa [pi, cellProb, A, integral_const] using hsum (fun _ => 1) (integrable_const 1)
  · intro j
    exact (hsum _ ((hcoord j).integrable (by norm_num))).trans (hcenter j)
  · let D : Fin part.size → X → ℝ := fun i => (A i).indicator (fun _ => 1)
    let U : Fin part.size → X → ℝ := fun i x => D i x - pi i
    have hD (i : Fin part.size) : MemLp (D i) 2 P0 :=
      (memLp_const (1 : ℝ)).indicator (hA i)
    have hU (i : Fin part.size) : MemLp (U i) 2 P0 :=
      (hD i).sub (memLp_const (pi i))
    have hprod (f g : X → ℝ) (hf : MemLp f 2 P0) (hg : MemLp g 2 P0) :
        Integrable (fun x => f x * g x) P0 := hf.integrable_mul hg
    have hmean (i : Fin part.size) : (∫ x, D i x ∂P0) = pi i := by
      change (∫ x, (A i).indicator (fun _ => (1 : ℝ)) x ∂P0) = pi i
      rw [integral_indicator (hA i), integral_const]
      simp [pi, cellProb, A]
    have hDD (i j : Fin part.size) :
        (∫ x, D i x * D j x ∂P0) = Matrix.diagonal pi i j := by
      have hd (x : X) : D i x * D j x = if i = j then D i x else 0 := by
        by_cases h : i = j
        · subst j
          by_cases hx : x ∈ A i <;> simp [D, Set.indicator, hx]
        · by_cases hx : x ∈ A i
          · have hy : x ∉ A j := fun hy => Set.disjoint_left.mp (hAd h) hx hy
            simp [D, Set.indicator, hx, hy, h]
          · simp [D, Set.indicator, hx, h]
      simp_rw [hd]
      by_cases h : i = j
      · subst j
        simpa using hmean i
      · simp [Matrix.diagonal, h]
    have hUU (i j : Fin part.size) : (∫ x, U i x * U j x ∂P0) = S i j := by
      have hi := (hD i).integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
      have hj := (hD j).integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
      calc
        _ = ∫ x, (D i x * D j x - D i x * pi j) - pi i * D j x + pi i * pi j ∂P0 := by
          congr 1
          funext x
          dsimp [U]
          ring
        _ = S i j := by
          have h1 : Integrable (fun x => D i x * D j x) P0 := hprod _ _ (hD i) (hD j)
          have h2 : Integrable (fun x => D i x * D j x - D i x * pi j) P0 :=
            h1.sub (hi.mul_const (pi j))
          have h3 : Integrable (fun x => D i x * D j x - D i x * pi j - pi i * D j x) P0 :=
            h2.sub (hj.const_mul (pi i))
          rw [integral_add h3 (integrable_const (pi i * pi j)),
              integral_sub h2 (hj.const_mul (pi i)), integral_sub h1 (hi.mul_const (pi j)),
              integral_mul_const, integral_const_mul, hDD, hmean, hmean, integral_const]
          simp [S, Matrix.vecMulVec] <;> ring
    have hUs (i : Fin part.size) (j : Fin p) :
        (∫ x, U i x * score x j ∂P0) = B i j := by
      have hd (x : X) : D i x * score x j = (A i).indicator (fun x => score x j) x := by
        by_cases hx : x ∈ A i <;> simp [D, Set.indicator, hx]
      simp only [U, sub_mul]
      rw [integral_sub (hprod _ _ (hD i) (hcoord j))
          (((hcoord j).integrable (by norm_num)).const_mul _), integral_const_mul, hcenter,
          mul_zero, sub_zero]
      rw [show B i j = ∫ x in A i, score x j ∂P0 from rfl]
      simp only [hd, integral_indicator (hA i)]
    let V : (Fin p ⊕ Fin part.size) → X → ℝ := Sum.elim (fun j x => score x j) U
    have hV (i : Fin p ⊕ Fin part.size) : MemLp (V i) 2 P0 := by
      cases i with
      | inl j => exact hcoord j
      | inr j => exact hU j
    let G := Matrix.fromBlocks (fisher P0 score) B.transpose B S
    have hG (i j : Fin p ⊕ Fin part.size) : G i j = ∫ x, V i x * V j x ∂P0 := by
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j =>
          change B j i = ∫ x, score x i * U j x ∂P0
          rw [← hUs j i]
          simp only [mul_comm]
      | inr i =>
        cases j with
        | inl j => exact (hUs i j).symm
        | inr j => exact (hUU i j).symm
    have hGpsd : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · change G.conjTranspose = G
        ext i j
        rw [Matrix.conjTranspose_apply, hG j i, hG i j]
        simp only [star_trivial, mul_comm]
      · intro v
        let F (i j : Fin p ⊕ Fin part.size) (x : X) : ℝ :=
          v i * (V i x * V j x * v j)
        have hF (i j : Fin p ⊕ Fin part.size) : Integrable (F i j) P0 :=
          ((hprod _ _ (hV i) (hV j)).mul_const (v j)).const_mul (v i)
        have hInt (i j : Fin p ⊕ Fin part.size) :
            (∫ x, F i j x ∂P0) = v i * (G i j * v j) := by
          dsimp [F]
          rw [integral_const_mul, integral_mul_const, hG]
        have hsq (x : X) : (∑ i, ∑ j, F i j x) = (∑ i, v i * V i x) ^ 2 := by
          rw [pow_two, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [F]
          ring
        calc
          0 ≤ ∫ x, (∑ i, ∑ j, F i j x) ∂P0 := by
            apply integral_nonneg
            intro x
            change 0 ≤ ∑ i, ∑ j, F i j x
            rw [hsq]
            positivity
          _ = ∑ i, ∑ j, ∫ x, F i j x ∂P0 := by
            have hrow (i : Fin p ⊕ Fin part.size) : Integrable (fun x => ∑ j, F i j x) P0 :=
              integrable_finset_sum Finset.univ (fun j _ => hF i j)
            rw [integral_finset_sum Finset.univ (fun i _ => hrow i)]
            apply Finset.sum_congr rfl
            intro i _
            exact integral_finset_sum Finset.univ (fun j _ => hF i j)
          _ = _ := by
            simp only [Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, hInt]
    letI : Invertible (fisher P0 score) := hFisher.isUnit.invertible
    have ht : B.transpose.conjTranspose = B := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hblock : (Matrix.fromBlocks (fisher P0 score) B.transpose B.transpose.conjTranspose S).PosSemidef := by
      rw [ht]
      exact hGpsd
    have hc := (hFisher.fromBlocks₁₁ B.transpose S).mp hblock
    rwa [ht] at hc
  /- @proof-region region.target-node.session.a2e1cc8ff6d7d8b4 end -/

end Statlib.Imported

