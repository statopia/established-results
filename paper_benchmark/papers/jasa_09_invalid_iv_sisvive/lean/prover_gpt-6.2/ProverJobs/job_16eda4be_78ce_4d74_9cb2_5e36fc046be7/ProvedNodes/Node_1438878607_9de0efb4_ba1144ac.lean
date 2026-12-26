import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Vocabulary
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base

namespace PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

set_option autoImplicit false in
theorem lasso_head_tail_cone_9de0efb4 : ∀ {n L s : ℕ} (hs : s ≤ L)
    (M : Matrix (Fin n) (Fin L) ℝ) (f : Fin n → ℝ)
    (aStar aHat : Fin L → ℝ) (hSparse : (sisVIVESupport aStar).card ≤ s)
    (lam : ℝ) (hLam : 0 < lam) (hScore : 3 * ‖M.transpose.mulVec f‖ ≤ lam)
    (hMin :
      let F (a : Fin L → ℝ) : ℝ :=
        (1 / 2 : ℝ) * sisVIVESqNorm (M.mulVec aStar + f - M.mulVec a) + lam * sisVIVEL1 a
      ∀ a : Fin L → ℝ, F aHat ≤ F a),
    ∃ u v : Fin L → ℝ,
      aHat - aStar = u + v ∧
      Disjoint (sisVIVESupport u) (sisVIVESupport v) ∧
      (sisVIVESupport u).card ≤ s ∧
      (s : ℝ) * ‖v‖ ≤ sisVIVEL1 u ∧
      sisVIVEL1 v ≤ 2 * sisVIVEL1 u := by
  /- @proof-region region.target-node.session.e2d272bb0b69523f begin -/
  classical
  intro n L s hs M f aStar aHat hSparse lam hLam hScore hMin
  let h : Fin L → ℝ := aHat - aStar
  let S := sisVIVESupport aStar
  let W (A : Finset (Fin L)) : ℝ := ∑ i ∈ A, |h i|
  have hsL : s ≤ Fintype.card (Fin L) := by simpa using hs
  obtain ⟨S', hSS', hS'⟩ := Finset.exists_superset_card_eq hSparse hsL
  let C := (Finset.univ : Finset (Finset (Fin L))).filter (fun A => A.card = s)
  have hC (A : Finset (Fin L)) : A ∈ C ↔ A.card = s := by simp [C]
  obtain ⟨T, hTC, hmax⟩ := Finset.exists_max_image C W ⟨S', (hC S').2 hS'⟩
  have hT := (hC T).1 hTC
  have htop (i j : Fin L) (hi : i ∈ T) (hj : j ∉ T) : |h j| ≤ |h i| := by
    have hj' : j ∉ T.erase i := fun hm => hj (Finset.mem_erase.mp hm).2
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hcard : (insert j (T.erase i)).card = s := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi]
      omega
    have hb := hmax _ ((hC _).2 hcard)
    dsimp [W] at hb
    rw [Finset.sum_insert hj', ← Finset.sum_erase_add T (fun k => |h k|) hi] at hb
    linarith
  let u : Fin L → ℝ := fun i => if i ∈ T then h i else 0
  let v : Fin L → ℝ := fun i => if i ∈ T then 0 else h i
  have huv : aHat - aStar = u + v := by
    funext i
    change h i = u i + v i
    by_cases hi : i ∈ T <;> simp [u, v, hi]
  have hmem (x : Fin L → ℝ) (i : Fin L) : i ∈ sisVIVESupport x ↔ x i ≠ 0 := by
    simp [sisVIVESupport]
  have huT : sisVIVESupport u ⊆ T := by
    intro i hi
    by_contra hn
    exact (hmem u i).1 hi (by simp [u, hn])
  have hdisj : Disjoint (sisVIVESupport u) (sisVIVESupport v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    exact (hmem v i).1 hv (by simp [v, huT hi])
  have huL : sisVIVEL1 u = W T := by
    unfold sisVIVEL1 W
    calc
      (∑ i : Fin L, |u i|) = ∑ i ∈ T, |u i| := by
        symm
        apply Finset.sum_subset (by simp)
        intro i _ hi
        simp [u, hi]
      _ = ∑ i ∈ T, |h i| := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [u, hi]
  have hsplit : sisVIVEL1 h = sisVIVEL1 u + sisVIVEL1 v := by
    unfold sisVIVEL1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [u, v, hi]
  have hnonneg (x : Fin L → ℝ) : 0 ≤ sisVIVEL1 x := by
    unfold sisVIVEL1
    positivity
  have htail : (s : ℝ) * ‖v‖ ≤ sisVIVEL1 u := by
    by_cases hz : s = 0
    · simpa [hz] using hnonneg u
    have hp : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hcoord (j : Fin L) : (s : ℝ) * |v j| ≤ sisVIVEL1 u := by
      by_cases hj : j ∈ T
      · simpa [v, hj] using hnonneg u
      rw [huL]
      calc
        (s : ℝ) * |v j| = ∑ i ∈ T, |h j| := by simp [v, hj, hT]
        _ ≤ W T := Finset.sum_le_sum (fun i hi => htop i j hi hj)
    have hb : ‖v‖ ≤ sisVIVEL1 u / (s : ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (hnonneg u) hp.le)).2
      intro j
      rw [Real.norm_eq_abs]
      apply (le_div_iff₀ hp).2
      simpa [mul_comm] using hcoord j
    simpa [mul_comm] using (le_div_iff₀ hp).1 hb
  have hSu : W S ≤ sisVIVEL1 u := by
    rw [huL]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSS' (fun i _ _ => abs_nonneg (h i))).trans
      (hmax S' ((hC S').2 hS'))
  have hpen : sisVIVEL1 aStar - sisVIVEL1 aHat ≤ sisVIVEL1 u - sisVIVEL1 v := by
    have hp (i : Fin L) : |aStar i| - |aHat i| ≤
        2 * (if i ∈ S then |h i| else 0) - |h i| := by
      by_cases hi : i ∈ S
      · have hh : |aStar i| - |aHat i| ≤ |h i| := by
          simpa [h, Pi.sub_apply, abs_sub_comm] using abs_sub_abs_le_abs_sub (aStar i) (aHat i)
        simp only [if_pos hi]
        linarith
      · have he : aStar i = 0 := by
          by_contra hn
          exact hi ((hmem aStar i).2 hn)
        simp [h, he, hi]
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun i _ => hp i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
    have hWS : W S = ∑ i : Fin L, if i ∈ S then |h i| else 0 := by
      have he : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      rw [← Finset.sum_filter, he]
    rw [← hWS] at hb
    change sisVIVEL1 aStar - sisVIVEL1 aHat ≤ 2 * W S - sisVIVEL1 h at hb
    linarith
  let z := M.mulVec h
  have hz : M.mulVec aStar + f - M.mulVec aHat = f - z := by
    dsimp [z, h]
    rw [Matrix.mulVec_sub]
    abel
  have hz₀ : M.mulVec aStar + f - M.mulVec aStar = f := by abel
  have hobj := hMin aStar
  change (1 / 2 : ℝ) * sisVIVESqNorm (M.mulVec aStar + f - M.mulVec aHat) + lam * sisVIVEL1 aHat ≤
    (1 / 2 : ℝ) * sisVIVESqNorm (M.mulVec aStar + f - M.mulVec aStar) + lam * sisVIVEL1 aStar at hobj
  rw [hz, hz₀] at hobj
  have hexpand : sisVIVESqNorm (f - z) = sisVIVESqNorm f + sisVIVESqNorm z - 2 * (f ⬝ᵥ z) := by
    unfold sisVIVESqNorm dotProduct
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (f i - z i)^2 = f i ^ 2 + z i ^ 2 - 2 * (f i * z i)
    ring
  have hquad : 0 ≤ sisVIVESqNorm z := by
    unfold sisVIVESqNorm
    positivity
  have hinner : f ⬝ᵥ z ≤ (lam / 3) * sisVIVEL1 h := by
    have he : f ⬝ᵥ z = M.transpose.mulVec f ⬝ᵥ h := by
      dsimp [z]
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [he]
    unfold dotProduct sisVIVEL1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hb : |(M.transpose.mulVec f) i| ≤ lam / 3 := by
      have hh := norm_le_pi_norm (M.transpose.mulVec f) i
      rw [Real.norm_eq_abs] at hh
      linarith
    calc
      (M.transpose.mulVec f) i * h i ≤ |(M.transpose.mulVec f) i * h i| := le_abs_self _
      _ = |(M.transpose.mulVec f) i| * |h i| := abs_mul _ _
      _ ≤ (lam / 3) * |h i| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hpen' := mul_le_mul_of_nonneg_left hpen hLam.le
  rw [hexpand] at hobj
  rw [hsplit] at hinner
  have hc : 0 ≤ lam * (2 * sisVIVEL1 u - sisVIVEL1 v) := by linarith
  have hcone : sisVIVEL1 v ≤ 2 * sisVIVEL1 u := by
    by_contra! hn
    exact (not_lt_of_ge hc) (mul_neg_of_pos_of_neg hLam (sub_neg.mpr hn))
  exact ⟨u, v, huv, hdisj, (Finset.card_le_card huT).trans hT.le, htail, hcone⟩
  /- @proof-region region.target-node.session.e2d272bb0b69523f end -/

end Statlib.Imported

