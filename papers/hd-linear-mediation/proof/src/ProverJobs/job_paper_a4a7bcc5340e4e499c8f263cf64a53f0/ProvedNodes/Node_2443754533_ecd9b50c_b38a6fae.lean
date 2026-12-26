import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem haar_orthogonal_coordinate_fourth_moments_ecd9b50c : ∀ (p : ℕ) (hp : 0 < p)
    (m : Measure (Matrix.orthogonalGroup (Fin p) ℝ))
    [Measure.IsHaarMeasure m] [IsProbabilityMeasure m]
    (w : Fin p → ℝ) (i j : Fin p),
    (∫ Q : Matrix.orthogonalGroup (Fin p) ℝ,
      ((Q.valᵀ *ᵥ w) i) ^ 2 * ((Q.valᵀ *ᵥ w) j) ^ 2 ∂m) =
      (dotProduct w w) ^ 2 * (1 + 2 * (if i = j then 1 else 0)) /
        ((p : ℝ) * ((p : ℝ) + 2)) := by
  /- @proof-region region.target-node.session.f3433601038be713 begin -/
  classical
  intro p hp m hm hprob w i j
  let G := Matrix.orthogonalGroup (Fin p) ℝ
  let x : G → Fin p → ℝ := fun Q => Q.valᵀ *ᵥ w
  have hnorm (Q : G) : ∑ a, x Q a ^ 2 = dotProduct w w := by
    calc
      ∑ a, x Q a ^ 2 = dotProduct (x Q) (x Q) := by simp [dotProduct, pow_two]
      _ = dotProduct w w := by
        change dotProduct (Q.valᵀ *ᵥ w) (Q.valᵀ *ᵥ w) = _
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff _ _).mp Q.property, Matrix.one_mulVec]
  have hact (Q R : G) : x (Q * R) = R.valᵀ *ᵥ x Q := by
    change (Q.val * R.val)ᵀ *ᵥ w = R.valᵀ *ᵥ (Q.valᵀ *ᵥ w)
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have heval (a b : Fin p) : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A a b) :=
    (continuous_apply b).comp (continuous_apply a)
  letI compactG : CompactSpace G := by
    apply isCompact_iff_compactSpace.mp
    have hc : IsCompact {A : Matrix (Fin p) (Fin p) ℝ | ∀ a b, A a b ∈ Set.Icc (-1 : ℝ) 1} :=
      isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => CompactIccSpace.isCompact_Icc))
    apply hc.of_isClosed_subset
    · have heq : (G : Set (Matrix (Fin p) (Fin p) ℝ)) = {A | A * Aᵀ = 1} := by
        ext A
        exact Matrix.mem_orthogonalGroup_iff _ _
      rw [heq]
      apply isClosed_eq _ continuous_const
      apply continuous_matrix
      intro a b
      change Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => ∑ k, A a k * A b k)
      have hc (k : Fin p) := (heval a k).mul (heval b k)
      fun_prop
    · intro A hA
      have hAA := (Matrix.mem_orthogonalGroup_iff _ _).mp hA
      have hb (a b : Fin p) : (A a b)^2 ≤ 1 := by
        have hs : ∑ k, (A a k)^2 = 1 := by
          have hh := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M a a) hAA
          simpa [Matrix.mul_apply, pow_two, Matrix.one_apply_eq] using hh
        rw [← hs]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (A a k)) (Finset.mem_univ b)
      intro a b
      exact ⟨by nlinarith [hb a b], by nlinarith [hb a b]⟩
  letI rightInv : m.IsMulRightInvariant := ⟨fun R => by
    letI : IsProbabilityMeasure (Measure.map (fun Q : G => Q * R) m) := ⟨by
      have hmeas : Measurable (fun Q : G => Q * R) := measurable_id.mul measurable_const
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ m⟩
  have htranslate (f : G → ℝ) (R : G) : (∫ Q, f (Q * R) ∂m) = ∫ Q, f Q ∂m := by
    exact integral_mul_right_eq_self f R
  have hcont (a : Fin p) : Continuous (fun Q : G => x Q a) := by
    change Continuous (fun Q : G => ∑ k, Q.val k a * w k)
    have hc (k : Fin p) : Continuous (fun Q : G => Q.val k a * w k) :=
      ((heval k a).comp continuous_subtype_val).mul continuous_const
    fun_prop
  have hint {f : G → ℝ} (hf : Continuous f) : Integrable f m := by
    apply hf.integrable_of_hasCompactSupport
    exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
  have hplane (a b : Fin p) (hab : a ≠ b) (s t : ℝ) (hst : s^2 + t^2 = 1) :
      ∃ R : G, ∀ Q : G, x (Q * R) a = s * x Q a + t * x Q b ∧
        x (Q * R) b = t * x Q a - s * x Q b := by
    clear_value compactG rightInv
    let δ : Fin p → Fin p → ℝ := fun k l => if k = l then 1 else 0
    let M : Matrix (Fin p) (Fin p) ℝ := fun k l =>
      if l = a then s * δ k a + t * δ k b
      else if l = b then t * δ k a - s * δ k b else δ k l
    have hδ (l : Fin p) (v : Fin p → ℝ) : ∑ k, δ k l * v k = v l := by
      simp [δ]
    have hlin (l : Fin p) (v : Fin p → ℝ) : (Mᵀ *ᵥ v) l =
        if l = a then s * v a + t * v b
        else if l = b then t * v a - s * v b else v l := by
      change (∑ k, M k l * v k) = _
      by_cases ha : l = a
      · simp only [M, ha, if_true, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hδ]
      · by_cases hb : l = b
        · subst l
          simp only [M, if_neg (Ne.symm hab), if_true, sub_mul, mul_assoc,
            Finset.sum_sub_distrib, ← Finset.mul_sum, hδ]
        · simp only [M, ha, hb, if_false, hδ]
    have horth : M ∈ G := by
      apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
      ext k l
      change (Mᵀ *ᵥ fun q => M q l) k = (1 : Matrix (Fin p) (Fin p) ℝ) k l
      rw [hlin, Matrix.one_apply]
      by_cases hka : k = a
      · subst k
        by_cases hla : l = a
        · subst l; simp [M, δ, hab, Ne.symm hab]; nlinarith only [hst]
        · by_cases hlb : l = b
          · subst l; simp [M, δ, hab, Ne.symm hab]; ring
          · simp [M, δ, hla, hlb, Ne.symm hla, Ne.symm hlb]
      · by_cases hkb : k = b
        · subst k
          by_cases hla : l = a
          · subst l; simp [M, δ, hab, Ne.symm hab]; ring
          · by_cases hlb : l = b
            · subst l; simp [M, δ, hab, Ne.symm hab]; nlinarith only [hst]
            · simp [M, δ, Ne.symm hab, hla, hlb, Ne.symm hla, Ne.symm hlb]
        · by_cases hla : l = a
          · subst l; simp [M, δ, hka, hkb]
          · by_cases hlb : l = b
            · subst l; simp [M, δ, Ne.symm hab, hka, hkb]
            · simp [M, δ, hka, hkb, hla, hlb]
    refine ⟨⟨M, horth⟩, fun Q => ?_⟩
    rw [hact]
    change (Mᵀ *ᵥ x Q) a = _ ∧ (Mᵀ *ᵥ x Q) b = _
    simp [hlin, Ne.symm hab]
  clear_value compactG rightInv
  let A (a : Fin p) : ℝ := ∫ Q : G, x Q a ^ 4 ∂m
  let B (a b : Fin p) : ℝ := ∫ Q : G, x Q a ^ 2 * x Q b ^ 2 ∂m
  have hA (a b : Fin p) : A a = A b := by
    by_cases hab : a = b
    · subst b; rfl
    obtain ⟨R, hR⟩ := hplane a b hab 0 1 (by norm_num)
    have hswap (Q : G) : x (Q * R) a = x Q b := by simpa using (hR Q).1
    simpa only [hswap] using (htranslate (fun Q => x Q a ^ 4) R).symm
  have hBint (a b : Fin p) : Integrable (fun Q : G => x Q a ^ 2 * x Q b ^ 2) m :=
    hint (((hcont a).pow 2).mul ((hcont b).pow 2))
  have hmix (a b : Fin p) (hab : a ≠ b) : A a = 3 * B a b := by
    let c : ℝ := Real.sqrt (1/2)
    have hc : c ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
    obtain ⟨R, hR⟩ := hplane a b hab c c (by rw [hc]; norm_num)
    have hsum : (∫ Q : G, x (Q * R) a ^ 4 + x (Q * R) b ^ 4 ∂m) = A a + A b := by
      have htransint (d : Fin p) : Integrable (fun Q : G => x (Q * R) d ^ 4) m := by
        have hmul : Continuous (fun Q : G => Q * R) := continuous_id.mul continuous_const
        exact hint (((hcont d).comp hmul).pow 4)
      rw [integral_add (htransint a) (htransint b)]
      exact congrArg₂ (· + ·) (htranslate (fun Q => x Q a ^ 4) R)
        (htranslate (fun Q => x Q b ^ 4) R)
    have hexpand (Q : G) : x (Q * R) a ^ 4 + x (Q * R) b ^ 4 =
        (1/2 : ℝ) * (x Q a ^ 4 + x Q b ^ 4 + 6 * (x Q a ^ 2 * x Q b ^ 2)) := by
      rw [(hR Q).1, (hR Q).2]
      calc
        _ = (c^2)^2 * (2 * (x Q a ^ 4 + x Q b ^ 4 + 6 * (x Q a ^ 2 * x Q b ^ 2))) := by ring
        _ = _ := by rw [hc]; ring
    have hlin : (∫ Q : G, (1/2 : ℝ) * (x Q a ^ 4 + x Q b ^ 4 +
        6 * (x Q a ^ 2 * x Q b ^ 2)) ∂m) = (1/2 : ℝ) * (A a + A b + 6 * B a b) := by
      rw [integral_const_mul, integral_add
        (hint (((hcont a).pow 4).add ((hcont b).pow 4))) ((hBint a b).const_mul 6),
        integral_add (hint ((hcont a).pow 4)) (hint ((hcont b).pow 4)), integral_const_mul]
    simp only [hexpand, hlin] at hsum
    linarith only [hsum, hA a b]
  let K : ℝ := A i / 3
  have hmoment (a b : Fin p) : B a b = K + (if a = b then 2 * K else 0) := by
    by_cases hab : a = b
    · subst b
      have hdiag : B a a = A a := by
        unfold B A
        congr 1
        funext Q
        ring
      rw [if_pos rfl, hdiag, hA a i]
      dsimp [K]
      ring
    · rw [if_neg hab, add_zero]
      dsimp [K]
      linarith only [hmix a b hab, hA a i]
  have hrow (a : Fin p) : (∑ b, B a b) = ((p : ℝ) + 2) * K := by
    simp only [hmoment, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmass : (dotProduct w w)^2 = (p : ℝ) * ((p : ℝ) + 2) * K := by
    have hinner (a : Fin p) : Integrable (fun Q : G => ∑ b, x Q a ^ 2 * x Q b ^ 2) m := by
      apply hint
      have hc (b : Fin p) := ((hcont a).pow 2).mul ((hcont b).pow 2)
      fun_prop
    have hsum (Q : G) : (∑ a, ∑ b, x Q a ^ 2 * x Q b ^ 2) = (dotProduct w w)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hnorm Q, pow_two]
    calc
      (dotProduct w w)^2 = (∫ _ : G, (dotProduct w w)^2 ∂m) := by
        simpa only [measure_univ, Measure.real, ENNReal.toReal_one, one_smul] using
          (integral_const (μ := m) ((dotProduct w w)^2)).symm
      _ = ∫ Q : G, (∑ a, ∑ b, x Q a ^ 2 * x Q b ^ 2) ∂m := by simp only [hsum]
      _ = ∑ a, ∑ b, B a b := by
        rw [integral_finset_sum _ (fun a _ => hinner a)]
        apply Finset.sum_congr rfl
        intro a _
        exact integral_finset_sum _ (fun b _ => hBint a b)
      _ = _ := by
        simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hden : (p : ℝ) * ((p : ℝ) + 2) ≠ 0 := by positivity
  change B i j = _
  rw [hmoment, eq_div_iff hden, hmass]
  split <;> ring
  /- @proof-region region.target-node.session.f3433601038be713 end -/

end Statlib.Imported

