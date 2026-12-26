import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3141253026_1983b478_ba698b7f

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem gaussian_pair_radius_second_moment_8e5afb08 : ∃ Cm : ℝ, 0 < Cm ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (p r : ℕ) (R : Matrix (Fin (p + p)) (Fin r) ℝ) (G : Ω → Fin r → ℝ),
        0 < p → 0 < r →
        (∀ j : Fin (p + p), ‖(WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r))‖ = 1) →
        Measurable G → IsGaussian (Measure.map G Q) →
        (∫ ω, G ω ∂Q) = 0 →
        (∀ a b : Fin r, covariance (fun ω => G ω a) (fun ω => G ω b) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) a b) →
        let row : Fin (p + p) → EuclideanSpace ℝ (Fin r) :=
          fun j => WithLp.toLp 2 (R j)
        let radius : (Fin r → ℝ) → ℝ := fun z =>
          1 + max (⨆ j : Fin (p + p), |R.mulVec z j|)
            (⨆ jk : {jk : Fin (p + p) × Fin (p + p) // jk.1 < jk.2},
              ‖(Submodule.span ℝ ({row jk.val.1, row jk.val.2} :
                  Set (EuclideanSpace ℝ (Fin r)))).starProjection (WithLp.toLp 2 z)‖)
        (∫ ω, (radius (G ω)) ^ (2 : ℕ) ∂Q) ≤ Cm * Real.log (Real.exp 1 * (p : ℝ)) := by
  /- @proof-region region.target-node.session.9f82dff3fb352ade begin -/
  classical
  refine ⟨400, by norm_num, ?_⟩
  intro Ω _ Q _ p r R G hp hr hR hG hGauss hmean hcov
  dsimp only
  let I := Fin (p + p)
  let J := {jk : I × I // jk.1 < jk.2}
  let E := EuclideanSpace ℝ (Fin r)
  let row : I → E := fun j => WithLp.toLp 2 (R j)
  let X : Ω → E := fun ω => WithLp.toLp 2 (G ω)
  let U : J → Submodule ℝ E := fun jk => Submodule.span ℝ {row jk.val.1, row jk.val.2}
  let A : I → Ω → ℝ := fun j ω => |R.mulVec (G ω) j|
  let B : J → Ω → ℝ := fun jk ω => ‖(U jk).starProjection (X ω)‖
  change ∫ ω, (1 + max (⨆ j, A j ω) (⨆ jk, B jk ω)) ^ 2 ∂Q ≤ _
  let i₀ : I := ⟨0, by change 0 < p + p; omega⟩
  let i₁ : I := ⟨1, by change 1 < p + p; omega⟩
  letI : Nonempty I := ⟨i₀⟩
  letI : Nonempty J := ⟨⟨(i₀, i₁), by change (0 : ℕ) < 1; omega⟩⟩
  have hcardJ : Fintype.card J ≤ (p + p) * (p + p) := by
    simpa [J, I, Fintype.card_prod] using
      (Fintype.card_subtype_le (fun jk : I × I => jk.1 < jk.2))
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hPpos : (0 : ℝ) < p := by linarith
  let K : ℝ := 24 * (p : ℝ) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hlogK : Real.log K ≤ 23 + 2 * Real.log (p : ℝ) := by
    have h24 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
    dsimp [K]
    rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) (by positivity), pow_two,
      Real.log_mul hPpos.ne' hPpos.ne']
    linarith
  have hlogP : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hP
  let H (v : E) (ω : Ω) : ℝ := Real.exp ((@inner ℝ E _ v (X ω)) ^ 2 / 4)
  have hscalar (v : E) (hv : ‖v‖ = 1) :
      Integrable (H v) Q ∧ (∫ ω, H v ω ∂Q) ≤ 2 :=
    unit_gaussian_direction_exp_square_1983b478 Q r G hG hGauss hmean hcov v hv
  have hA (j : I) (ω : Ω) : A j ω ^ 2 = (@inner ℝ E _ (row j) (X ω)) ^ 2 := by
    dsimp [A]
    rw [sq_abs]
    congr 1
    simp [E, PiLp.inner_apply, Matrix.mulVec, dotProduct, row, X, mul_comm]
  let d (jk : J) := Module.finrank ℝ (U jk)
  have hd (jk : J) : d jk ≤ 2 := by
    change Module.finrank ℝ ↥(Submodule.span ℝ {row jk.val.1, row jk.val.2}) ≤ 2
    refine (finrank_span_le_card (R := ℝ) ({row jk.val.1, row jk.val.2} : Set E)).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  let b (jk : J) : OrthonormalBasis (Fin (d jk)) ℝ (U jk) := stdOrthonormalBasis ℝ (U jk)
  let v (jk : J) (k : Fin (d jk)) : E := b jk k
  have hv (jk : J) (k : Fin (d jk)) : ‖v jk k‖ = 1 :=
    (b jk).orthonormal.norm_eq_one k
  have hB (jk : J) (ω : Ω) :
      B jk ω ^ 2 = ∑ k : Fin (d jk), (@inner ℝ E _ (v jk k) (X ω)) ^ 2 := by
    let y := (U jk).orthogonalProjection (X ω)
    change ‖y‖ ^ 2 = _
    calc
      ‖y‖ ^ 2 = ‖(b jk).repr y‖ ^ 2 := by rw [(b jk).repr.norm_map]
      _ = ∑ k : Fin (d jk), (@inner ℝ E _ (v jk k) (X ω)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro k _
        rw [OrthonormalBasis.repr_apply_apply,
          Submodule.inner_orthogonalProjection_eq_of_mem_left]
        simp [Real.norm_eq_abs, sq_abs, v]
  have hsum {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) (C : ℝ)
      (hf : ∀ i, Integrable (f i) Q ∧ (∫ ω, f i ω ∂Q) ≤ C) :
      Integrable (fun ω => ∑ i, f i ω) Q ∧
        (∫ ω, ∑ i, f i ω ∂Q) ≤ (Fintype.card ι : ℝ) * C := by
    refine ⟨integrable_finset_sum _ (fun i _ => (hf i).1), ?_⟩
    rw [integral_finset_sum _ (fun i _ => (hf i).1)]
    calc
      _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => (hf i).2)
      _ = _ := by simp
  let T₁ (ω : Ω) : ℝ := ∑ j : I, H (row j) ω
  let T₂ (ω : Ω) : ℝ := ∑ jk : J, ∑ k : Fin (d jk), H (v jk k) ω
  let T (ω : Ω) : ℝ := T₁ ω + T₂ ω
  have hT₁ : Integrable T₁ Q ∧ (∫ ω, T₁ ω ∂Q) ≤ (Fintype.card I : ℝ) * 2 :=
    hsum (fun j => H (row j)) 2 (fun j => hscalar (row j) (hR j))
  have hT₂ : Integrable T₂ Q ∧ (∫ ω, T₂ ω ∂Q) ≤ (Fintype.card J : ℝ) * 4 := by
    refine hsum _ 4 (fun jk => ?_)
    have h := hsum (fun k => H (v jk k)) 2 (fun k => hscalar (v jk k) (hv jk k))
    refine ⟨h.1, h.2.trans ?_⟩
    have hh : (d jk : ℝ) ≤ 2 := by exact_mod_cast hd jk
    simpa using (show (d jk : ℝ) * 2 ≤ 4 by linarith)
  have hTint : Integrable T Q := hT₁.1.add hT₂.1
  have hTbound : (∫ ω, T ω ∂Q) ≤ K := by
    have hI : (Fintype.card I : ℝ) = (p : ℝ) + p := by simp [I]
    have hJ : (Fintype.card J : ℝ) ≤ ((p : ℝ) + p) * ((p : ℝ) + p) := by
      exact_mod_cast hcardJ
    have hp2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) hPpos.le]
    change (∫ ω, T₁ ω + T₂ ω ∂Q) ≤ K
    rw [integral_add hT₁.1 hT₂.1]
    have h₁ := hT₁.2
    have h₂ := hT₂.2
    dsimp [K]
    rw [hI] at h₁
    nlinarith
  let L (ω : Ω) : ℝ := Real.log K + T ω / K
  have hT₁pos (ω : Ω) : 0 ≤ T₁ ω :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hT₂pos (ω : Ω) : 0 ≤ T₂ ω :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have hL (ω : Ω) (x : ℝ) (hx : Real.exp (x ^ 2 / 4) ≤ T ω) : x ^ 2 ≤ 4 * L ω := by
    have hl := Real.add_one_le_exp (x ^ 2 / 4 - Real.log K)
    rw [Real.exp_sub, Real.exp_log hK] at hl
    have hh := div_le_div_of_nonneg_right hx hK.le
    dsimp only [L]
    linarith
  have ha₁ (ω : Ω) (j : I) : H (row j) ω ≤ T ω := by
    have h : H (row j) ω ≤ T₁ ω :=
      Finset.single_le_sum (f := fun i => H (row i) ω)
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    change H (row j) ω ≤ T₁ ω + T₂ ω
    linarith [hT₂pos ω]
  have ha₂ (ω : Ω) (jk : J) (k : Fin (d jk)) : H (v jk k) ω ≤ T ω := by
    have h₁ : H (v jk k) ω ≤ ∑ l : Fin (d jk), H (v jk l) ω :=
      Finset.single_le_sum (f := fun l => H (v jk l) ω)
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    have h₂ : (∑ l : Fin (d jk), H (v jk l) ω) ≤ T₂ ω :=
      Finset.single_le_sum (f := fun i : J => ∑ l : Fin (d i), H (v i l) ω)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (Finset.mem_univ jk)
    change H (v jk k) ω ≤ T₁ ω + T₂ ω
    linarith [hT₁pos ω]
  have hAsq (ω : Ω) (j : I) : A j ω ^ 2 ≤ 4 * L ω := by
    rw [hA]
    exact hL ω _ (ha₁ ω j)
  have hLpos (ω : Ω) : 0 ≤ L ω := by
    linarith [hAsq ω i₀, sq_nonneg (A i₀ ω)]
  have hBsq (ω : Ω) (jk : J) : B jk ω ^ 2 ≤ 8 * L ω := by
    rw [hB]
    have hh : (d jk : ℝ) ≤ 2 := by exact_mod_cast hd jk
    calc
      _ ≤ ∑ _k : Fin (d jk), 4 * L ω :=
        Finset.sum_le_sum (fun k _ => hL ω _ (ha₂ ω jk k))
      _ = (d jk : ℝ) * (4 * L ω) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (hLpos ω)]
  let F (ω : Ω) : ℝ := (1 + max (⨆ j, A j ω) (⨆ jk, B jk ω)) ^ 2
  have hF (ω : Ω) : F ω ≤ 2 + 16 * L ω := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => A j ω)
    obtain ⟨jk, hjk⟩ := exists_eq_ciSup_of_finite (f := fun jk => B jk ω)
    change (1 + max (⨆ j, A j ω) (⨆ jk, B jk ω)) ^ 2 ≤ _
    rw [← hj, ← hjk]
    rcases max_cases (A j ω) (B jk ω) with h | h
    · rw [h.1]
      nlinarith [sq_nonneg (A j ω - 1), hAsq ω j, hLpos ω]
    · rw [h.1]
      nlinarith [sq_nonneg (B jk ω - 1), hBsq ω jk]
  have hLint : Integrable L Q := (integrable_const _).add (hTint.div_const K)
  have hLi : (∫ ω, L ω ∂Q) ≤ Real.log K + 1 := by
    change (∫ ω, Real.log K + T ω / K ∂Q) ≤ _
    rw [integral_add (integrable_const _) (hTint.div_const K), integral_div]
    have hh : (∫ ω, T ω ∂Q) / K ≤ 1 := (div_le_iff₀ hK).2 (by simpa using hTbound)
    simpa using add_le_add_left hh (Real.log K)
  change (∫ ω, F ω ∂Q) ≤ _
  calc
    _ ≤ ∫ ω, 2 + 16 * L ω ∂Q :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => sq_nonneg _))
        ((integrable_const _).add (hLint.const_mul 16)) (Filter.Eventually.of_forall hF)
    _ = 2 + 16 * (∫ ω, L ω ∂Q) := by
      rw [integral_add (integrable_const _) (hLint.const_mul 16), integral_const_mul]
      simp
    _ ≤ 400 * Real.log (Real.exp 1 * (p : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hPpos.ne', Real.log_exp]
      linarith
  /- @proof-region region.target-node.session.9f82dff3fb352ade end -/

end Statlib.Imported

