import ZeroScanEval

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

namespace Scan

/-- Equivalence between parity vectors indexed by the inactive coordinate list and parity
functions on the inactive subtype. -/
noncomputable def inactiveParityEquiv {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    Parity (inactiveList σ).length ≃ ({i : Fin d // i ∈ inactiveList σ} → Bool) :=
  (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)).arrowCongr
    (Equiv.refl Bool)

noncomputable def parityOfInactive {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) :
    Parity (inactiveList σ).length :=
  (inactiveParityEquiv σ).symm ε

lemma parityOfInactive_apply {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (i : Fin (inactiveList σ).length) :
    parityOfInactive σ ε i =
      ε ⟨(nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) i).1,
        (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) i).2⟩ := by
  classical
  unfold parityOfInactive inactiveParityEquiv
  rw [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
  rfl

lemma boundaryProduct_eq_liftedRho {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (x : E d) :
    boundaryProduct σ ε x =
      ∏ i : Fin (inactiveList σ).length,
        liftedRho (parityOfInactive σ ε i)
          (x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inl i))) := by
  classical
  let e := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  calc
    boundaryProduct σ ε x
        = ∏ i : {i : Fin d // i ∈ inactiveList σ}, rhoBool (ε i) (x.ofLp i.1) := rfl
    _ = ∏ i : Fin (inactiveList σ).length, rhoBool (ε (e i)) (x.ofLp (e i).1) := by
          rw [← Equiv.prod_comp e (fun i : {i : Fin d // i ∈ inactiveList σ} =>
            rhoBool (ε i) (x.ofLp i.1))]
    _ = ∏ i : Fin (inactiveList σ).length,
          liftedRho (parityOfInactive σ ε i)
            (x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inl i))) := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [parityOfInactive_apply, zeroCoordEquiv_symm_inl_apply]
          rfl

/-- Evaluation of the lifted pinned detail network, specialized to a zero-order active
pattern.  It approximates the rescaled active boundary term, multiplied by the inactive
endpoint product, with the product-stage error. -/
theorem liftedPinnedDetailNet_zero_eval_error {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    let lev := zeroLev σ hr
    let e := zeroScannerCoeff (s := s) (f := f) σ hr ε
    let A := zeroEnvelope s σ hr
    let net := liftedPinnedDetailNet (zeroCoordEquiv σ hr) lev e A B hd
      (parityOfInactive σ ε)
    |Net.eval net x -
        (zeroScale s σ)⁻¹ * optOpList (activeList σ) σ (boundaryTerm σ ε f) x *
          boundaryProduct σ ε x| ≤
      (2 : ℝ) ^ d * A *
        (6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)) := by
  classical
  let lev := zeroLev σ hr
  let e := zeroScannerCoeff (s := s) (f := f) σ hr ε
  let A := zeroEnvelope s σ hr
  let eps := parityOfInactive σ ε
  let net := liftedPinnedDetailNet (zeroCoordEquiv σ hr) lev e A B hd eps
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have he : ∀ a a0, |e a a0| ≤ A := fun a a0 =>
    zeroScannerCoeff_bound hf hd hs σ hne hr ε a a0
  have hy0 : ∀ j : Fin d, 0 ≤ x.ofLp j := fun j => (hx j).1
  have hy1 : ∀ j : Fin d, x.ofLp j ≤ 1 := fun j => (hx j).2
  have herr := liftedPinnedDetailNet_eval_error (zeroCoordEquiv σ hr) lev e
    hApos B hd hB eps hy0 hy1 he
  have hbprod : (∏ i : Fin (inactiveList σ).length,
      liftedRho (eps i)
        (x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inl i)))) =
      boundaryProduct σ ε x := by
    exact (boundaryProduct_eq_liftedRho σ hr ε x).symm
  have hact : (fun i => x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inr i))) =
      zeroActiveVec σ hr x := by
    funext i
    rfl
  have hcross := crossDetailValue_zeroScannerCoeff hf hd hs σ hne hr ε x hx
  rw [hbprod, hact, hcross] at herr
  simpa [net, lev, e, A, eps, Net.eval] using herr

end Scan

end LipschitzNN

namespace LipschitzNN

lemma zeroEta_eq_half_add_kappa (d : ℕ) (s : ℝ) :
    zeroEta d s = 1 / 2 + zeroKappa d s := by
  unfold zeroEta zeroKappa
  ring

lemma zeroEta_gt_half {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    (1 / 2 : ℝ) < zeroEta d s := by
  rw [zeroEta_eq_half_add_kappa]
  have hk := zeroKappa_pos (by omega) hs
  linarith

lemma zeroEta_le_one {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    zeroEta d s ≤ 1 := by
  rw [zeroEta_eq_half_add_kappa]
  have hk : zeroKappa d s ≤ 1 / 4 := by
    unfold zeroKappa
    have := zeroZeta_le_quarter d s
    linarith
  linarith

noncomputable def zeroActLevEquiv {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    Fin ((activeList σ).length - 1 + 1) ≃ {i : Fin d // i ∈ activeList σ} :=
  zeroCoordActiveEquiv σ hr

lemma zeroEnvelopeFactor_eq_coordH {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) :
    zeroEnvelopeFactor s σ =
      ∏ i : Fin ((activeList σ).length - 1 + 1),
        (Scan.coordH (zeroLev σ hr) i) ^ zeroEta d s := by
  classical
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  let eSet : {i : Fin d // i ∈ activeList σ} ≃ {i : Fin d // i ∈ activeFinset σ} :=
    Equiv.subtypeEquivRight (fun i => by simp [activeFinset])
  have hprod1 : zeroEnvelopeFactor s σ =
      ∏ j : {i : Fin d // i ∈ activeList σ},
        (activeH σ j.1) ^ zeroEta d s := by
    unfold zeroEnvelopeFactor zeroWeightProduct
    rw [← Equiv.prod_comp eAct
      (fun j : {i : Fin d // i ∈ activeList σ} => (activeH σ j.1) ^ zeroEta d s)]
    rfl
  have hprod2 : (∏ j : {i : Fin d // i ∈ activeList σ},
        (activeH σ j.1) ^ zeroEta d s) =
      ∏ i : Fin ((activeList σ).length - 1 + 1),
        (activeH σ ((zeroCoordActiveEquiv σ hr i).1)) ^ zeroEta d s := by
    have hc := Equiv.prod_comp (zeroCoordActiveEquiv σ hr)
      (fun j : {i : Fin d // i ∈ activeList σ} => (activeH σ j.1) ^ zeroEta d s)
    rw [← hc]
  rw [hprod1, hprod2]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [coordH_zeroLev σ hr i, zeroCoordActiveEquiv_apply]

lemma zeroEnvelope_eq_coordH {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) :
    zeroEnvelope s σ hr =
      (2 : ℝ) ^ d * zeroMinH σ hr *
        ∏ i : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) i) ^ zeroEta d s := by
  rw [zeroEnvelope, zeroEnvelopeFactor_eq_coordH]

lemma zeroMinH_le_coordH {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (i : Fin ((activeList σ).length - 1 + 1)) :
    zeroMinH σ hr ≤ Scan.coordH (zeroLev σ hr) i := by
  classical
  let e := zeroCoordActiveEquiv σ hr
  let sub : {i : Fin d // i ∈ activeFinset σ} := ⟨(e i).1, by
    simp [activeFinset, e, zeroCoordActiveEquiv]
    exact (e i).2⟩
  let j := (activeEquiv σ).symm sub
  have hj : activeEquiv σ j = sub := (activeEquiv σ).apply_symm_apply sub
  have hmin := zeroMinH_le σ hr j
  have hcoord : Scan.coordH (zeroLev σ hr) i = activeH σ (activeEquiv σ j).1 := by
    rw [coordH_zeroLev, zeroCoordActiveEquiv_apply]
    rw [hj]
  rw [hcoord]
  exact hmin

lemma coordH_pow_prod_le_one {d J : ℕ} (s : ℝ) (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    (∏ i : Fin ((activeList σ).length - 1 + 1),
      (Scan.coordH (zeroLev σ hr) i) ^ zeroEta d s) ≤ 1 := by
  refine Finset.prod_le_one (fun i _ => Real.rpow_nonneg (Scan.coordH_pos _ _).le _) ?_
  intro i _
  exact Real.rpow_le_one (Scan.coordH_pos _ _).le (Scan.coordH_le_one _ _)
    (zeroEta_pos (by omega) hs).le

lemma zeroEnvelope_le_two_pow {d J : ℕ} (s : ℝ) (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    zeroEnvelope s σ hr ≤ (2 : ℝ) ^ d := by
  rw [zeroEnvelope_eq_coordH]
  have hmin0 : 0 ≤ zeroMinH σ hr := zeroMinH_nonneg σ hr
  have hmin1 : zeroMinH σ hr ≤ 1 := zeroMinH_le_one σ hr
  have hprod := coordH_pow_prod_le_one s σ hr hd hs
  have hprod0 : 0 ≤ ∏ i : Fin ((activeList σ).length - 1 + 1),
      (Scan.coordH (zeroLev σ hr) i) ^ zeroEta d s := by
    exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Scan.coordH_pos _ _).le _)
  calc
    (2 : ℝ) ^ d * zeroMinH σ hr *
        (∏ i : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) i) ^ zeroEta d s)
        ≤ (2 : ℝ) ^ d * 1 * 1 := by
          exact mul_le_mul (mul_le_mul (le_refl _) hmin1 hmin0 (by positivity))
            hprod hprod0 (by positivity)
    _ = (2 : ℝ) ^ d := by ring


end LipschitzNN
