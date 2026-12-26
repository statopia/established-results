import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2313086439_65a2e088_c6645142

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported
open scoped Matrix.Norms.L2Operator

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
theorem lasso_deterministic_support_stability_0b9b119c : ∀ (n p : ℕ) (hp : 0 < p) (X : LassoDesign n p) (fitPath : LassoPath n p)
    (hKKT : ∀ (u : LassoVec n) (t : ℝ), 0 < t →
      let fitted := fitPath.fit X u t
      let residual := u - X.mulVec fitted
      ∀ j : Fin p,
        let g := (X.transpose.mulVec residual) j / t
        |g| ≤ 1 ∧ (j ∈ lassoSupport fitted → g = Real.sign (fitted j)))
    (y y' : LassoVec n) (ell lam : ℝ) (hEll : 0 < ell) (hLam : 0 < lam)
    (a nu xi b0 K B rho : ℝ)
    (haPos : 0 < a) (haLt : a < 1) (hNu : 0 < nu) (hXi : 0 < xi)
    (hb0 : 0 < b0) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hPenalty : |lam - ell| ≤ a * ell / 2)
    (hPerturb : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (y - y')‖ +
      2 * |lam - ell| * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y'‖ / ell ≤ B)
    (hOperator : ‖X‖ ≤ K)
    (hSparse : ∀ v : LassoVec p, ((lassoSupport v).card : ℝ) ≤ rho * (p : ℝ) →
      b0 * ‖(EuclideanSpace.equiv (Fin p) ℝ).symm v‖ ≤
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (X.mulVec v)‖)
    (hCap : ((lassoSupport (fitPath.fit X y ell)).card : ℝ) / (p : ℝ) + 3 * xi ≤ rho)
    (hBand :
      let b := fitPath.fit X y ell
      let corr := X.transpose.mulVec (y - X.mulVec b)
      let Sa := Finset.univ.filter (fun j : Fin p => 1 - a ≤ |corr j / ell|)
      ((Sa \ lassoSupport b).card : ℝ) / (p : ℝ) ≤ 2 * xi)
    (hSmall :
      let b := fitPath.fit X y ell
      let small := Finset.univ.filter (fun j : Fin p => 0 < |b j| ∧ |b j| < nu)
      (small.card : ℝ) / (p : ℝ) ≤ 2 * xi)
    (hBudgetCorr : (K * B) ^ 2 ≤ (a * ell / 2) ^ 2 * xi * (p : ℝ))
    (hBudgetCoef : B ^ 2 ≤ (b0 * nu) ^ 2 * xi * (p : ℝ)),
    let S := lassoSupport (fitPath.fit X y ell)
    let S' := lassoSupport (fitPath.fit X y' lam)
    ∀ T : Finset (Fin p),
      let discoveries (A : Finset (Fin p)) : ℝ × ℝ :=
        (((A \ T).card : ℝ) / (p : ℝ), ((A ∩ T).card : ℝ) / (p : ℝ))
      ‖discoveries S' - discoveries S‖ ≤ 6 * xi := by
  /- @proof-region region.target-node.session.b2ce4ef0716ba008 begin -/
  classical
  intro n p hp X fitPath hKKT y y' ell lam hEll hLam a nu xi b0 K B rho
    haPos haLt hNu hXi hb0 hK hB hPenalty hPerturb hOperator hSparse hCap hBand hSmall
    hBudgetCorr hBudgetCoef S S' T discoveries
  let b := fitPath.fit X y ell
  let b' := fitPath.fit X y' lam
  let r := y - X.mulVec b
  let r' := y' - X.mulVec b'
  let Sa := Finset.univ.filter (fun j : Fin p => 1 - a ≤ |(X.transpose.mulVec r) j / ell|)
  let Small := Finset.univ.filter (fun j : Fin p => 0 < |b j| ∧ |b j| < nu)
  let E (d : ℕ) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  change ((Sa \ S).card : ℝ) / p ≤ 2 * xi at hBand
  change (Small.card : ℝ) / p ≤ 2 * xi at hSmall
  change (S.card : ℝ) / p + 3 * xi ≤ rho at hCap
  have hsupp {d : ℕ} (v : LassoVec d) (j : Fin d) : j ∈ lassoSupport v ↔ v j ≠ 0 := by
    simp [lassoSupport]
  have hE (d : ℕ) (v : LassoVec d) : ‖E d v‖ = Real.sqrt (∑ j : Fin d, (v j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖v j‖ ^ 2 = (v j) ^ 2
    simpa only [Real.norm_eq_abs] using sq_abs (v j)
  have hNorms : ‖E n (r - r')‖ ≤ B ∧ ‖E n (X.mulVec (b - b'))‖ ≤ B := by
    change ‖E n (y - y')‖ + 2 * |lam - ell| * ‖E n y'‖ / ell ≤ B at hPerturb
    rw [hE, hE] at hPerturb
    rw [hE, hE]
    exact lasso_kkt_perturbation_bounds_65a2e088 n p X fitPath hKKT y y' ell lam B hEll hLam hPerturb
  have hCorr : ‖E p (X.transpose.mulVec (r - r'))‖ ≤ K * B := by
    have ht : ‖X.transpose‖ = ‖X‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose X
    calc
      ‖E p (X.transpose.mulVec (r - r'))‖ ≤ ‖X.transpose‖ * ‖E n (r - r')‖ :=
        Matrix.l2_opNorm_mulVec X.transpose (E n (r - r'))
      _ ≤ K * B := mul_le_mul (ht ▸ hOperator) hNorms.1 (norm_nonneg _) hK
  have countBound (A : Finset (Fin p)) (v : LassoVec p) (c L : ℝ)
      (hc : 0 < c) (hcoords : ∀ j ∈ A, c ≤ |v j|)
      (hbudget : ‖E p v‖ ^ 2 ≤ c ^ 2 * L) : (A.card : ℝ) ≤ L := by
    have hs : (A.card : ℝ) * c ^ 2 ≤ ‖E p v‖ ^ 2 := by
      rw [hE, Real.sq_sqrt (by positivity)]
      calc
        (A.card : ℝ) * c ^ 2 = ∑ _j ∈ A, c ^ 2 := by simp
        _ ≤ ∑ j ∈ A, (v j) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← sq_abs (v j)]
          exact (sq_le_sq₀ hc.le (abs_nonneg _)).2 (hcoords j hj)
        _ ≤ ∑ j : Fin p, (v j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intros; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < c ^ 2 by positivity)
    calc
      (A.card : ℝ) * c ^ 2 ≤ c ^ 2 * L := hs.trans hbudget
      _ = L * c ^ 2 := by ring
  have absCorrOnSupport (u : LassoVec n) (t : ℝ) (ht : 0 < t) (j : Fin p)
      (hj : j ∈ lassoSupport (fitPath.fit X u t)) :
      |(X.transpose.mulVec (u - X.mulVec (fitPath.fit X u t))) j| = t := by
    have he := (hKKT u t ht j).2 hj
    change (X.transpose.mulVec (u - X.mulVec (fitPath.fit X u t))) j / t =
      Real.sign (fitPath.fit X u t j) at he
    have hs : |Real.sign (fitPath.fit X u t j)| = 1 := by
      rcases lt_or_gt_of_ne ((hsupp _ j).1 hj) with hn | hp'
      · rw [Real.sign_of_neg hn]; norm_num
      · rw [Real.sign_of_pos hp']; norm_num
    have h : |(X.transpose.mulVec (u - X.mulVec (fitPath.fit X u t))) j / t| =
        |Real.sign (fitPath.fit X u t j)| := congrArg (fun x : ℝ => |x|) he
    rw [abs_div, abs_of_pos ht, hs] at h
    exact (div_eq_iff (ne_of_gt ht)).1 h |>.trans (one_mul t)
  have hOutside : ((S' \ Sa).card : ℝ) ≤ xi * p := by
    refine countBound (S' \ Sa) (X.transpose.mulVec (r - r')) (a * ell / 2) (xi * p) (by positivity) ?_ ?_
    · intro j hj
      obtain ⟨hjS', hjSa⟩ := Finset.mem_sdiff.1 hj
      have ht : |(X.transpose.mulVec r') j| = lam := absCorrOnSupport y' lam hLam j hjS'
      have ha : |(X.transpose.mulVec r) j| / ell < 1 - a := by
        have hn : ¬ 1 - a ≤ |(X.transpose.mulVec r) j / ell| := by
          simpa [Sa] using hjSa
        simpa only [abs_div, abs_of_pos hEll] using lt_of_not_ge hn
      have ha' := (div_lt_iff₀ hEll).1 ha
      have hpen := (abs_le.1 hPenalty).1
      rw [Matrix.mulVec_sub]
      change a * ell / 2 ≤ |(X.transpose.mulVec r) j - (X.transpose.mulVec r') j|
      have hd := abs_sub_abs_le_abs_sub ((X.transpose.mulVec r') j) ((X.transpose.mulVec r) j)
      rw [abs_sub_comm ((X.transpose.mulVec r') j) ((X.transpose.mulVec r) j), ht] at hd
      linarith
    · rw [← mul_assoc]
      exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK hB)).2 hCorr).trans hBudgetCorr
  have hGain : ((S' \ S).card : ℝ) ≤ 3 * xi * p := by
    have hs : S' \ S ⊆ (S' \ Sa) ∪ (Sa \ S) := by
      intro j hj
      obtain ⟨hjS', hjS⟩ := Finset.mem_sdiff.1 hj
      by_cases hjSa : j ∈ Sa
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨hjSa, hjS⟩))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2 ⟨hjS', hjSa⟩))
    have hcard : ((S' \ S).card : ℝ) ≤ ((S' \ Sa).card : ℝ) + ((Sa \ S).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le (S' \ Sa) (Sa \ S))
    have hband := (div_le_iff₀ hpR).1 hBand
    linarith
  have hDiffSupp : ((lassoSupport (b - b')).card : ℝ) ≤ rho * p := by
    have hsub : lassoSupport (b - b') ⊆ S ∪ (S' \ S) := by
      intro j hj
      by_cases hjS : j ∈ S
      · exact Finset.mem_union.2 (Or.inl hjS)
      · have hz : b j = 0 := by
          by_contra h
          exact hjS ((hsupp _ j).2 h)
        have hjS' : j ∈ S' := by
          apply (hsupp _ j).2
          intro hz'
          change b' j = 0 at hz'
          have hn := (hsupp _ j).1 hj
          change b j - b' j ≠ 0 at hn
          simp [hz, hz'] at hn
        exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨hjS', hjS⟩))
    have hcard : ((lassoSupport (b - b')).card : ℝ) ≤ (S.card : ℝ) + ((S' \ S).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S (S' \ S))
    have hc : (S.card : ℝ) / p ≤ rho - 3 * xi := by linarith only [hCap]
    have hc' := (div_le_iff₀ hpR).1 hc
    linarith
  have hLarge : (((S \ S') \ Small).card : ℝ) ≤ xi * p := by
    refine countBound ((S \ S') \ Small) (b - b') nu (xi * p) hNu ?_ ?_
    · intro j hj
      obtain ⟨hjj, hjSmall⟩ := Finset.mem_sdiff.1 hj
      obtain ⟨hjS, hjS'⟩ := Finset.mem_sdiff.1 hjj
      have hz : b' j = 0 := by
        by_contra h
        exact hjS' ((hsupp _ j).2 h)
      have hpos : 0 < |b j| := abs_pos.2 ((hsupp _ j).1 hjS)
      change nu ≤ |b j - b' j|
      rw [hz, sub_zero]
      apply le_of_not_gt
      intro hlt
      apply hjSmall
      exact Finset.mem_filter.2 ⟨by simp, hpos, hlt⟩
    · have hmul := (hSparse (b - b') hDiffSupp).trans hNorms.2
      have hsq := (sq_le_sq₀ (mul_nonneg hb0.le (norm_nonneg _)) hB).2 hmul
      have hsq' := hsq.trans hBudgetCoef
      rw [mul_pow, mul_pow, mul_assoc, mul_assoc] at hsq'
      exact le_of_mul_le_mul_left hsq' (by positivity)
  have hLoss : ((S \ S').card : ℝ) ≤ 3 * xi * p := by
    have hc : ((S \ S').card : ℝ) ≤ (((S \ S') \ Small).card : ℝ) + (Small.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S \ S') (t := Small))
    have hs := (div_le_iff₀ hpR).1 hSmall
    linarith
  have hSelected (A A' : Finset (Fin p)) (h₁ : A' \ A ⊆ S' \ S) (h₂ : A \ A' ⊆ S \ S') :
      |(A'.card : ℝ) / p - (A.card : ℝ) / p| ≤ 6 * xi := by
    have hg : (A'.card : ℝ) ≤ ((S' \ S).card : ℝ) + (A.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := A') (t := A)).trans
        (Nat.add_le_add_right (Finset.card_le_card h₁) A.card)
    have hl : (A.card : ℝ) ≤ ((S \ S').card : ℝ) + (A'.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := A) (t := A')).trans
        (Nat.add_le_add_right (Finset.card_le_card h₂) A'.card)
    rw [← sub_div, abs_div, abs_of_pos hpR, div_le_iff₀ hpR, abs_le]
    constructor <;> linarith
  rw [Prod.norm_def]
  change max ‖((S' \ T).card : ℝ) / p - ((S \ T).card : ℝ) / p‖
      ‖((S' ∩ T).card : ℝ) / p - ((S ∩ T).card : ℝ) / p‖ ≤ 6 * xi
  simp only [Real.norm_eq_abs]
  apply max_le
  · apply hSelected (S \ T) (S' \ T) <;> intro j hj <;> simp only [Finset.mem_sdiff] at hj ⊢ <;> tauto
  · apply hSelected (S ∩ T) (S' ∩ T) <;> intro j hj <;>
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢ <;> tauto
  /- @proof-region region.target-node.session.b2ce4ef0716ba008 end -/

end

end Statlib.Imported

