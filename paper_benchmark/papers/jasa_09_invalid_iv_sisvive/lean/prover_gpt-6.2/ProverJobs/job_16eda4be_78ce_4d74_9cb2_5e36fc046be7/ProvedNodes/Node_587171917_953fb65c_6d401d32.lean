import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Vocabulary
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ProvedNodes.Node_1438878607_9de0efb4_ba1144ac
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ExternalNodes.Node_8dbed52c4d76417bae73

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
theorem lasso_rip_head_bound_953fb65c : ∀ {n L s : ℕ}
    (hsPos : 1 ≤ s) (hsLe : s ≤ L)
    (M : Matrix (Fin n) (Fin L) ℝ) (f : Fin n → ℝ)
    (aStar aHat : Fin L → ℝ) (hSparse : (sisVIVESupport aStar).card ≤ s)
    (lam : ℝ) (hLam : 0 < lam) (hScore : 3 * ‖M.transpose.mulVec f‖ ≤ lam)
    (hMin :
      let F (a : Fin L → ℝ) : ℝ :=
        (1 / 2 : ℝ) * sisVIVESqNorm (M.mulVec aStar + f - M.mulVec a) + lam * sisVIVEL1 a
      ∀ a : Fin L → ℝ, F aHat ≤ F a)
    (ell U : ℝ)
    (hRIP : ∀ x : Fin L → ℝ, (sisVIVESupport x).card ≤ 2 * s →
      ell * sisVIVESqNorm x ≤ sisVIVESqNorm (M.mulVec x) ∧
      sisVIVESqNorm (M.mulVec x) ≤ U * sisVIVESqNorm x)
    (hGap : 0 < 2 * ell - U),
    ∃ u v : Fin L → ℝ,
      aHat - aStar = u + v ∧
      Disjoint (sisVIVESupport u) (sisVIVESupport v) ∧
      (sisVIVESupport u).card ≤ s ∧
      (s : ℝ) * ‖v‖ ≤ sisVIVEL1 u ∧
      sisVIVEL1 v ≤ 2 * sisVIVEL1 u ∧
      sisVIVEL2 u ≤ (4 / 3 : ℝ) * lam * Real.sqrt (s : ℝ) / (2 * ell - U) := by
  /- @proof-region region.target-node.session.9e5657078e46ab1b begin -/
  classical
  intro n L s hsPos hsLe M f aStar aHat hSparse lam hLam hScore hMin ell U hRIP hGap
  obtain ⟨u, v, huv, hd, hu, hvInf, hvOne⟩ :=
    lasso_head_tail_cone_9de0efb4 hsLe M f aStar aHat hSparse lam hLam hScore hMin
  refine ⟨u, v, huv, hd, hu, hvInf, hvOne, ?_⟩
  let r := M.mulVec aStar + f - M.mulVec aHat
  have hFit : ∀ j : Fin L, |(M.transpose.mulVec r) j| ≤ lam := by
    intro j
    let c := (M.transpose.mulVec r) j
    change |c| ≤ lam
    by_contra! hbad
    let Q := sisVIVESqNorm (M.col j)
    have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg ((M.col j) i))
    let t := (|c| - lam) / (Q + 1)
    have ht : 0 < t := div_pos (sub_pos.mpr hbad) (by linarith)
    have htEq : t * (Q + 1) = |c| - lam :=
      div_mul_cancel₀ _ (by linarith)
    let d := if c < 0 then -t else t
    have hdAbs : |d| = t := by
      dsimp [d]
      split_ifs <;> simp [abs_of_pos ht]
    have hdDot : d * c = t * |c| := by
      dsimp [d]
      split_ifs with hc
      · rw [abs_of_neg hc]; ring
      · rw [abs_of_nonneg (le_of_not_gt hc)]
    have hdSq : d ^ 2 = t ^ 2 := by rw [← sq_abs, hdAbs]
    let w : Fin L → ℝ := fun k => if j = k then d else 0
    have hMw : M.mulVec w = d • M.col j := by
      funext i
      change (∑ k : Fin L, M i k * (if j = k then d else 0)) = d * M i j
      simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
      ring
    have hL1w : sisVIVEL1 (aHat + w) ≤ sisVIVEL1 aHat + t := by
      have hw : (∑ k : Fin L, |w k|) = t := by
        dsimp [w]
        simp only [apply_ite abs, abs_zero, Fintype.sum_ite_eq, hdAbs]
      unfold sisVIVEL1
      rw [← hw, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_add_le (aHat i) (w i))
    have hres : M.mulVec aStar + f - M.mulVec (aHat + w) = r - d • M.col j := by
      rw [Matrix.mulVec_add, hMw]
      dsimp [r]
      abel
    have hcSum : (∑ i : Fin n, r i * (M.col j) i) = c := by
      change (∑ i : Fin n, r i * M i j) = ∑ i : Fin n, M i j * r i
      simp only [mul_comm]
    have hExpand : sisVIVESqNorm (r - d • M.col j) =
        sisVIVESqNorm r - 2 * d * c + d ^ 2 * Q := by
      unfold sisVIVESqNorm
      change (∑ i : Fin n, (r i - d * (M.col j) i) ^ 2) = _
      conv_rhs => rw [← hcSum]
      change _ = (∑ i : Fin n, (r i) ^ 2) - 2 * d * (∑ i : Fin n, r i * (M.col j) i) +
        d ^ 2 * (∑ i : Fin n, ((M.col j) i) ^ 2)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hm := hMin (aHat + w)
    change (1 / 2 : ℝ) * sisVIVESqNorm r + lam * sisVIVEL1 aHat ≤
      (1 / 2 : ℝ) * sisVIVESqNorm (M.mulVec aStar + f - M.mulVec (aHat + w)) +
        lam * sisVIVEL1 (aHat + w) at hm
    rw [hres, hExpand, mul_assoc (2 : ℝ) d c, hdDot, hdSq] at hm
    have hpen := mul_le_mul_of_nonneg_left hL1w hLam.le
    have hδ : t * Q ≤ |c| - lam := by nlinarith only [htEq, ht]
    have hδt := mul_le_mul_of_nonneg_left hδ ht.le
    have hstrict := mul_pos ht (sub_pos.mpr hbad)
    nlinarith only [hm, hpen, hδt, hstrict]
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hSq {m : ℕ} (x : Fin m → ℝ) : 0 ≤ sisVIVESqNorm x := by
    unfold sisVIVESqNorm
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hL2Sq {m : ℕ} (x : Fin m → ℝ) : sisVIVEL2 x ^ 2 = sisVIVESqNorm x :=
    Real.sq_sqrt (hSq x)
  have hHeadOne : sisVIVEL1 u ≤ Real.sqrt (s : ℝ) * sisVIVEL2 u := by
    have h1 : (∑ i ∈ sisVIVESupport u, |u i|) = sisVIVEL1 u := by
      unfold sisVIVESupport sisVIVEL1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : u i = 0 <;> simp [hi]
    have h2 : (∑ i ∈ sisVIVESupport u, (u i) ^ 2) = sisVIVESqNorm u := by
      unfold sisVIVESupport sisVIVESqNorm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : u i = 0 <;> simp [hi]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (sisVIVESupport u) (fun _ => (1 : ℝ)) (fun i => |u i|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs, h1, h2] at hc
    have hcard : ((sisVIVESupport u).card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu
    have hb := hc.trans (mul_le_mul_of_nonneg_right hcard (hSq u))
    have hs2 := Real.sq_sqrt hsR.le
    have hh2 := hL2Sq u
    have hnon : 0 ≤ Real.sqrt (s : ℝ) * sisVIVEL2 u :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have heq : (Real.sqrt (s : ℝ) * sisVIVEL2 u) ^ 2 = (s : ℝ) * sisVIVESqNorm u := by
      rw [mul_pow, hs2, hh2]
    rw [← heq] at hb
    nlinarith
  have hCross : |dotProduct (M.mulVec u) (M.mulVec v)| ≤
      (U - ell) * sisVIVEL2 u ^ 2 := by
    have hExt := PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported.paper_5cbd69039d64412b8466e306f4f74ff6 M s s (by omega) (by omega)
    unfold PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported.sisVIVEROC
      PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported.sisVIVERIPUpperConstant
      PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported.sisVIVERIPLowerConstant at hExt
    let UB : Set ℝ := {a | ∀ x : Fin L → ℝ, (sisVIVESupport x).card ≤ s + s →
      sisVIVESqNorm (M.mulVec x) ≤ a * sisVIVESqNorm x}
    let LB : Set ℝ := {a | ∀ x : Fin L → ℝ, (sisVIVESupport x).card ≤ s + s →
      a * sisVIVESqNorm x ≤ sisVIVESqNorm (M.mulVec x)}
    let P (x y : Fin L → ℝ) : Prop := (sisVIVESupport x).card ≤ s ∧
      (sisVIVESupport y).card ≤ s ∧ Disjoint (sisVIVESupport x) (sisVIVESupport y)
    let C : Set ℝ := {a | 0 ≤ a ∧ ∀ x y : Fin L → ℝ,
      (sisVIVESupport x).card ≤ s → (sisVIVESupport y).card ≤ s →
      Disjoint (sisVIVESupport x) (sisVIVESupport y) →
      |dotProduct (M.mulVec x) (M.mulVec y)| ≤ a * sisVIVEL2 x * sisVIVEL2 y}
    have hnondeg : ¬ (L = 0 ∨ s + s = 0) := by omega
    simp only [if_neg hnondeg] at hExt
    change sInf C ≤ (1 / 2 : ℝ) * (sInf UB - sSup LB) at hExt
    have hUm : U ∈ UB := fun x hx => (hRIP x (by omega)).2
    have hLm : ell ∈ LB := fun x hx => (hRIP x (by omega)).1
    let j : Fin L := ⟨0, by omega⟩
    let e : Fin L → ℝ := fun k => if j = k then 1 else 0
    have heSq : sisVIVESqNorm e = 1 := by
      simp only [sisVIVESqNorm, e, apply_ite (fun z : ℝ => z ^ 2), one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), Fintype.sum_ite_eq]
    have heCard : (sisVIVESupport e).card ≤ s + s := by
      have heSub : sisVIVESupport e ⊆ {j} := by
        intro k hk
        rw [Finset.mem_singleton]
        have hn : e k ≠ 0 := (Finset.mem_filter.mp hk).2
        by_contra hne
        exact hn (if_neg (Ne.symm hne))
      have h := Finset.card_le_card heSub
      rw [Finset.card_singleton] at h
      omega
    let b := sisVIVESqNorm (M.mulVec e)
    have hUBL : BddBelow UB := by
      refine ⟨b, ?_⟩
      intro a ha
      have h := ha e heCard
      simpa only [heSq, mul_one] using h
    have hLBU : BddAbove LB := by
      refine ⟨b, ?_⟩
      intro a ha
      have h := ha e heCard
      simpa only [heSq, mul_one] using h
    have hU0 : 0 ≤ U := by
      have h := hUm e heCard
      rw [heSq, mul_one] at h
      exact (hSq _).trans h
    have hUC : U ∈ C := by
      refine ⟨hU0, ?_⟩
      intro x y hx hy _
      have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M.mulVec x) (M.mulVec y)
      change dotProduct (M.mulVec x) (M.mulVec y) ^ 2 ≤
        sisVIVESqNorm (M.mulVec x) * sisVIVESqNorm (M.mulVec y) at hC
      have hh := mul_le_mul (hRIP x (by omega)).2 (hRIP y (by omega)).2
        (hSq _) (mul_nonneg hU0 (hSq x))
      apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hU0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      calc
        _ ≤ _ := hC.trans hh
        _ = (U * sisVIVEL2 x * sisVIVEL2 y) ^ 2 := by
          rw [mul_pow, mul_pow, hL2Sq x, hL2Sq y]
          ring
    have hClosed : IsClosed C := by
      have hset : C = Set.Ici 0 ∩ ⋂ (x : Fin L → ℝ) (y : Fin L → ℝ) (_ : P x y),
          {a : ℝ | |dotProduct (M.mulVec x) (M.mulVec y)| ≤ a * sisVIVEL2 x * sisVIVEL2 y} := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, Set.mem_setOf_eq]
        change (0 ≤ a ∧ _) ↔ (0 ≤ a ∧ _)
        constructor
        · rintro ⟨ha, hab⟩
          exact ⟨ha, fun x y hxy => hab x y hxy.1 hxy.2.1 hxy.2.2⟩
        · rintro ⟨ha, hab⟩
          exact ⟨ha, fun x y hx hy hdxy => hab x y ⟨hx, hy, hdxy⟩⟩
      rw [hset]
      apply IsClosed.inter isClosed_Ici
      refine isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun _ => ?_)))
      exact isClosed_le continuous_const ((continuous_id.mul continuous_const).mul continuous_const)
    have hLeast : IsLeast C (sInf C) := hClosed.isLeast_csInf ⟨U, hUC⟩
      ⟨0, fun _ ha => ha.1⟩
    have ht0 : 0 ≤ sInf C := hLeast.1.1
    have htG : 2 * sInf C ≤ U - ell := by
      linarith [csInf_le hUBL hUm, le_csSup hLBU hLm]
    have hc := ext_lemma_5_1_of_cai_and_zhang_2013_db4d645b M s hsPos hsLe u v hd hu
      (sInf C) hLeast
    have hu1 : 0 ≤ sisVIVEL1 u := Finset.sum_nonneg (fun i _ => abs_nonneg (u i))
    have hmax : max ‖v‖ (sisVIVEL1 v / (s : ℝ)) ≤ 2 * sisVIVEL1 u / (s : ℝ) := by
      apply max_le
      · apply (le_div_iff₀ hsR).2
        rw [mul_comm ‖v‖]
        linarith
      · exact (div_le_div_iff_of_pos_right hsR).2 hvOne
    have hfactor : 0 ≤ sInf C * sisVIVEL2 u * Real.sqrt (s : ℝ) :=
      mul_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc
      _ ≤ sInf C * sisVIVEL2 u * Real.sqrt (s : ℝ) * (2 * sisVIVEL1 u / (s : ℝ)) :=
        hc.trans (mul_le_mul_of_nonneg_left hmax hfactor)
      _ ≤ sInf C * sisVIVEL2 u * Real.sqrt (s : ℝ) *
          (2 * (Real.sqrt (s : ℝ) * sisVIVEL2 u) / (s : ℝ)) := by
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hsR).2
          (mul_le_mul_of_nonneg_left hHeadOne (by norm_num))) hfactor
      _ = (2 * sInf C) * sisVIVEL2 u ^ 2 := by
        calc
          _ = (2 * sInf C) * sisVIVEL2 u ^ 2 * (Real.sqrt (s : ℝ) ^ 2 / (s : ℝ)) := by ring
          _ = _ := by rw [Real.sq_sqrt hsR.le, div_self hsR.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right htG (sq_nonneg _)
  have hGradient : dotProduct (M.mulVec u) (M.mulVec (aHat - aStar)) ≤
      (4 / 3 : ℝ) * lam * sisVIVEL1 u := by
    let g := M.transpose.mulVec (M.mulVec (aHat - aStar))
    have hr : M.mulVec (aHat - aStar) = f - r := by
      rw [Matrix.mulVec_sub]
      dsimp [r]
      abel
    have hg : g = M.transpose.mulVec f - M.transpose.mulVec r := by
      dsimp [g]
      rw [hr, Matrix.mulVec_sub]
    have hgBound (j : Fin L) : |g j| ≤ (4 / 3 : ℝ) * lam := by
      have hj : |(M.transpose.mulVec f) j| ≤ ‖M.transpose.mulVec f‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ _
      have htri := abs_sub ((M.transpose.mulVec f) j) ((M.transpose.mulVec r) j)
      rw [hg]
      change |(M.transpose.mulVec f) j - (M.transpose.mulVec r) j| ≤ _
      linarith [hFit j]
    have hadj : dotProduct (M.mulVec u) (M.mulVec (aHat - aStar)) = dotProduct g u := by
      rw [dotProduct_comm (M.mulVec u), Matrix.dotProduct_mulVec]
      rw [← Matrix.transpose_transpose M, Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [hadj]
    unfold dotProduct sisVIVEL1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      g j * u j ≤ |g j * u j| := le_abs_self _
      _ = |g j| * |u j| := abs_mul _ _
      _ ≤ (4 / 3 : ℝ) * lam * |u j| := mul_le_mul_of_nonneg_right (hgBound j) (abs_nonneg _)
  have hEnergy : (2 * ell - U) * sisVIVEL2 u ^ 2 ≤
      dotProduct (M.mulVec u) (M.mulVec (aHat - aStar)) := by
    have hlo := (hRIP u (by omega)).1
    have hself : dotProduct (M.mulVec u) (M.mulVec u) = sisVIVESqNorm (M.mulVec u) := by
      simp only [dotProduct, sisVIVESqNorm, pow_two]
    rw [huv, Matrix.mulVec_add, dotProduct_add, hself]
    have hh := neg_abs_le (dotProduct (M.mulVec u) (M.mulVec v))
    rw [← hL2Sq u] at hlo
    linarith
  have hfinal := hEnergy.trans (hGradient.trans
    (mul_le_mul_of_nonneg_left hHeadOne (by positivity : 0 ≤ (4 / 3 : ℝ) * lam)))
  rw [le_div_iff₀ hGap]
  by_cases he : sisVIVEL2 u = 0
  · rw [he, zero_mul]
    positivity
  · have hp : 0 < sisVIVEL2 u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm he)
    apply le_of_mul_le_mul_right _ hp
    calc
      (sisVIVEL2 u * (2 * ell - U)) * sisVIVEL2 u =
          (2 * ell - U) * sisVIVEL2 u ^ 2 := by ring
      _ ≤ (4 / 3 : ℝ) * lam * (Real.sqrt (s : ℝ) * sisVIVEL2 u) := hfinal
      _ = ((4 / 3 : ℝ) * lam * Real.sqrt (s : ℝ)) * sisVIVEL2 u := by ring
  /- @proof-region region.target-node.session.9e5657078e46ab1b end -/

end Statlib.Imported

