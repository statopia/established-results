import ScannerCertificates

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

noncomputable def invCoordH {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) : ℝ :=
  (coordH lev i)⁻¹

lemma invCoordH_eq_pow {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) :
    invCoordH lev i = (2 : ℝ) ^ lev i := by
  unfold invCoordH coordH
  rw [inv_inv]

lemma invCoordH_nonneg {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) :
    0 ≤ invCoordH lev i := by
  rw [invCoordH_eq_pow]
  positivity

lemma invCoordH_pos {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) :
    0 < invCoordH lev i := by
  rw [invCoordH_eq_pow]
  positivity

lemma card_innerCell_real {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    (Fintype.card (InnerCell lev) : ℝ) = invCoordH lev 0 := by
  simp [InnerCell, invCoordH_eq_pow]

lemma card_outerCell_real {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    (Fintype.card (OuterCell lev) : ℝ) =
      ∏ q : Fin m, invCoordH lev q.succ := by
  classical
  simp [OuterCell, invCoordH_eq_pow, Fintype.card_pi]

/-- The normalized coefficient-insertion budget used by a multivariate scanner. -/
noncomputable def writeBudget {m : ℕ} (lev : Fin (m + 1) → ℕ) (E : ℝ) : ℝ :=
  E ^ 2 * ((∏ i : Fin (m + 1), invCoordH lev i) *
    (4 / (coordH lev 0) ^ 2 + ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2))

/-- The normalized reset budget used by a multivariate scanner. -/
noncomputable def resetBudget {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) : ℝ :=
  A ^ 2 * ((∏ q : Fin m, invCoordH lev q.succ) *
    (∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2))

lemma writeBudget_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) {E : ℝ} :
    0 ≤ writeBudget lev E := by
  unfold writeBudget
  have hprod : 0 ≤ ∏ i : Fin (m + 1), invCoordH lev i :=
    Finset.prod_nonneg (fun i _ => invCoordH_nonneg lev i)
  have hsum : 0 ≤ 4 / (coordH lev 0) ^ 2 +
      ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2 := by
    positivity
  positivity

lemma resetBudget_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ resetBudget lev A := by
  unfold resetBudget
  have hprod : 0 ≤ ∏ q : Fin m, invCoordH lev q.succ :=
    Finset.prod_nonneg (fun q _ => invCoordH_nonneg lev q.succ)
  have hsum : 0 ≤ ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2 := by positivity
  positivity

lemma outerResetExp_eq_sum {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    outerResetExp lev A = ∑ q : Fin m, (A / coordH lev q.succ) ^ 2 := by
  unfold outerResetExp
  rw [Rstar_sq]
  rfl

lemma insertExp_le_envelope {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (a : OuterCell lev) {e0 E : ℝ} (he : |e0| ≤ E) :
    insertExp lev a e0 ≤
      E ^ 2 * (4 / (coordH lev 0) ^ 2 +
        ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2) := by
  have h0 : 0 ≤ E := (abs_nonneg e0).trans he
  have hcoeff : |e0| ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (abs_nonneg e0) he 2
  have hnonnegQ : ∀ q : Fin m, 0 ≤ 1 / (coordH lev q.succ) ^ 2 := by
    intro q; positivity
  have hinsert : insertExp lev a e0 =
      |e0| ^ 2 * (4 / (coordH lev 0) ^ 2 +
        ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2) := by
    unfold insertExp insertC insertM
    have hC : (2 * |e0| / coordH lev 0) ^ 2 =
        |e0| ^ 2 * (4 / (coordH lev 0) ^ 2) := by
      field_simp [(coordH_pos lev 0).ne']
      ring
    have hM : ∀ q : Fin m, (|e0| / coordH lev q.succ) ^ 2 =
        |e0| ^ 2 * (1 / (coordH lev q.succ) ^ 2) := by
      intro q
      field_simp [(coordH_pos lev q.succ).ne']
    rw [hC]
    simp_rw [hM]
    rw [← Finset.mul_sum]
    ring
  rw [hinsert]
  have hfac : 0 ≤ 4 / (coordH lev 0) ^ 2 +
      ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hcoeff hfac

lemma outerResetExp_nonneg' {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ outerResetExp lev A := outerResetExp_nonneg lev A

lemma fullScan_splitFactor_le_budget {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A E : ℝ)
    (hE : 0 ≤ E) (hA : 0 ≤ A)
    (he : ∀ a a0, |e a a0| ≤ E)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (fullScan lev e A).splitFactor
        prev hprev ≤
      Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
  classical
  have hbase := fullScan_splitFactor_le lev e A prev hprev
  let F : OuterCell lev → ℝ := fun a =>
    outerResetExp lev A +
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum
  have hlist : ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map F).sum ≤
      ∑ a : OuterCell lev, F a := by
    refine list_sum_le_fintype_sum (lexCells m (fun q : Fin m => 2 ^ lev q.succ))
      (lexCells_nodup _) F ?_
    intro a
    unfold F
    exact add_nonneg (outerResetExp_nonneg' lev A)
      (List.sum_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨a0, _, rfl⟩
        exact insertExp_nonneg lev a (e a a0)))
  have hinner : ∀ a : OuterCell lev,
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum ≤
        invCoordH lev 0 *
          (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
            ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
    intro a
    have hmap : ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum =
        ∑ a0 : InnerCell lev, insertExp lev a (e a a0) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rw [hmap]
    calc
      (∑ a0 : InnerCell lev, insertExp lev a (e a a0))
          ≤ ∑ _a0 : InnerCell lev,
              (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
                ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            refine Finset.sum_le_sum ?_
            intro a0 _
            exact insertExp_le_envelope lev a (he a a0)
      _ = (Fintype.card (InnerCell lev) : ℝ) *
            (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
              ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
      _ = invCoordH lev 0 *
            (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
              ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            rw [card_innerCell_real]
  let R : OuterCell lev → ℝ := fun a => outerResetExp lev A
  let W : OuterCell lev → ℝ := fun a => invCoordH lev 0 *
    (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
      ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2))
  have hFsum : (∑ a : OuterCell lev, F a) ≤
      (∑ a : OuterCell lev, R a) + (∑ a : OuterCell lev, W a) := by
    calc
      (∑ a : OuterCell lev, F a)
          = ∑ a : OuterCell lev, (outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum) := rfl
      _ = (∑ a : OuterCell lev, outerResetExp lev A) +
            ∑ a : OuterCell lev,
              ((List.finRange (2 ^ lev 0)).map
                (fun a0 => insertExp lev a (e a a0))).sum := by
            rw [Finset.sum_add_distrib]
      _ ≤ (∑ a : OuterCell lev, R a) + (∑ a : OuterCell lev, W a) := by
            refine add_le_add le_rfl ?_
            refine Finset.sum_le_sum ?_
            intro a _
            linarith [hinner a]
  have hRsum : (∑ a : OuterCell lev, R a) = resetBudget lev A := by
    simp only [R, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (OuterCell lev)).card : ℝ) =
        (Fintype.card (OuterCell lev) : ℝ) := by simp
    rw [hcard, card_outerCell_real]
    unfold resetBudget outerResetExp
    rw [Rstar_sq]
    let S : ℝ := ∑ x : Fin m, 1 / (coordH lev x.succ) ^ 2
    have hsum : (∑ x : Fin m, resetR lev A x ^ 2) = A ^ 2 * S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp only [resetR, div_eq_mul_inv, mul_pow, inv_pow]
      ring
    rw [hsum]
    ring
  have hWsum : (∑ a : OuterCell lev, W a) = writeBudget lev E := by
    simp only [W, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (OuterCell lev)).card : ℝ) =
        (Fintype.card (OuterCell lev) : ℝ) := by simp
    rw [hcard, card_outerCell_real]
    unfold writeBudget
    simp_rw [Fin.prod_univ_succ]
    ring
  have hsum : (∑ a : OuterCell lev, F a) ≤ resetBudget lev A + writeBudget lev E := by
    calc
      (∑ a : OuterCell lev, F a) ≤ (∑ a : OuterCell lev, R a) +
          (∑ a : OuterCell lev, W a) := hFsum
      _ = resetBudget lev A + writeBudget lev E := by rw [hRsum, hWsum]
  calc
    (fullScan lev e A).splitFactor prev hprev
        ≤ Real.exp ((m : ℝ) + (∑ a : OuterCell lev, F a)) := by
          refine hbase.trans (Real.exp_le_exp.mpr ?_)
          linarith
    _ ≤ Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
          apply Real.exp_le_exp.mpr
          linarith

lemma fullScan_toNet_ssnpp_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A E : ℝ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m)))
    (hE : 0 ≤ E) (hA : 0 ≤ A) (he : ∀ a a0, |e a a0| ≤ E)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily eIdx prev).Nonempty) :
    Net.ssnppAux ((fullScan lev e A).toNetAtWith eIdx)
        (mapFinFamily eIdx prev) hfin ≤
      Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
  have hfb := SigBlock.fineBound_toNetAtWith_split eIdx (fullScan lev e A) prev hprev hfin
  have hss := Net.ssnppAux_le_of_fineBound hfb hfin
  exact hss.trans (fullScan_splitFactor_le_budget lev e A E hE hA he prev hprev)

end Scan

end LipschitzNN
