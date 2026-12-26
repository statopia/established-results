import IntermediateTheta

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

open Scan

/-- The coordinate ordering used by the scanner lift, with the scan dimension written as
`m + 1` where `m = intermediateN - 1`. -/
noncomputable def intermediateLiftedCoordEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    Fin d ≃ Fin (intermediateQP σ) ⊕ Fin (intermediateN α σ - 1 + 1) := by
  classical
  exact (intermediateCoordEquiv α σ).trans
    (Equiv.sumCongr (Equiv.refl _) (finCongr (by unfold intermediateN; omega)))

lemma intermediateLiftedCoordEquiv_symm_inl {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateQP σ)) :
    (intermediateLiftedCoordEquiv α σ hq).symm (Sum.inl p) =
      (intermediateCoordEquiv α σ).symm (Sum.inl p) := by
  classical
  simp [intermediateLiftedCoordEquiv]

/-- The pinned parity on the scanner-inactive block induced by `ε`. -/
noncomputable def intermediatePinEps {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    Parity (intermediateQP σ) :=
  fun p => ε ⟨(intermediateSigmaSplitEquiv σ).symm (Sum.inl p),
    intermediateSigmaSplitEquiv_symm_inl σ p⟩

lemma intermediateSigmaSplitEquiv_symm_inl_eq_nodup {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateQP σ)) :
    (intermediateSigmaSplitEquiv σ).symm (Sum.inl p) =
      (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) p).1 := by
  classical
  unfold intermediateSigmaSplitEquiv zeroSumEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_apply]
  rfl

lemma product_liftedRho_pinned_eq_inactiveProduct {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) (x : E d) :
    (∏ p : Fin (intermediateQP σ),
        liftedRho (intermediatePinEps α σ ε p)
          (x.ofLp ((intermediateCoordEquiv α σ).symm (Sum.inl p)))) =
      inactiveProduct σ ε (alphaInactiveVec α x) := by
  classical
  let e := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  have hcoord : ∀ p : Fin (intermediateQP σ),
      x.ofLp ((intermediateCoordEquiv α σ).symm (Sum.inl p)) =
        (alphaInactiveVec α x).ofLp
          ((intermediateSigmaSplitEquiv σ).symm (Sum.inl p)) := by
    intro p
    rw [intermediateCoordEquiv_symm_pinned]
    simp [alphaInactiveVec]
  calc
    (∏ p : Fin (intermediateQP σ),
        liftedRho (intermediatePinEps α σ ε p)
          (x.ofLp ((intermediateCoordEquiv α σ).symm (Sum.inl p))))
        = ∏ p : Fin (intermediateQP σ),
            endpointRho
              (ε ⟨(intermediateSigmaSplitEquiv σ).symm (Sum.inl p),
                intermediateSigmaSplitEquiv_symm_inl σ p⟩)
              ((alphaInactiveVec α x).ofLp
                ((intermediateSigmaSplitEquiv σ).symm (Sum.inl p))) := by
          refine Finset.prod_congr rfl ?_
          intro p _
          rw [hcoord p]
          simp [intermediatePinEps, endpointRho, liftedRho]
    _ = ∏ i : {i : Fin (alphaM α) // i ∈ inactiveList σ},
          endpointRho (ε i) ((alphaInactiveVec α x).ofLp i.1) := by
          refine Fintype.prod_equiv e _ _ ?_
          intro p
          have hs : (⟨(intermediateSigmaSplitEquiv σ).symm (Sum.inl p),
              intermediateSigmaSplitEquiv_symm_inl σ p⟩ :
              {i : Fin (alphaM α) // i ∈ inactiveList σ}) = e p :=
            Subtype.ext (intermediateSigmaSplitEquiv_symm_inl_eq_nodup α σ p)
          exact congrArg (fun i : {i : Fin (alphaM α) // i ∈ inactiveList σ} =>
            endpointRho (ε i) ((alphaInactiveVec α x).ofLp i.1)) hs
    _ = inactiveProduct σ ε (alphaInactiveVec α x) := rfl

lemma liftedPinnedBranchSum_intermediate {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d) :
    let lev := intermediateCrossLev α σ hq
    let e := intermediateScannerCoeff α f s η σ ε hq
    let A := intermediateEnvelope α f J s η σ ε
    liftedPinnedBranchSum (intermediateLiftedCoordEquiv α σ hq) lev A
        (fun p => x.ofLp ((intermediateLiftedCoordEquiv α σ hq).symm (Sum.inl p)))
        ((fullScan lev e A).evalVec
          (crossInitState (intermediateCrossPoint α σ hq x)))
        (intermediatePinEps α σ ε) =
      crossDetailValue lev e A (intermediateCrossPoint α σ hq x) *
        inactiveProduct σ ε (alphaInactiveVec α x) := by
  classical
  intro lev e A
  let p : Fin (intermediateQP σ) → ℝ :=
    fun r => x.ofLp ((intermediateLiftedCoordEquiv α σ hq).symm (Sum.inl r))
  let a : Fin (intermediateN α σ - 1 + 1) → ℝ := intermediateCrossPoint α σ hq x
  have hp0 : ∀ r, 0 ≤ p r := fun r => (hx _).1
  have hp1 : ∀ r, p r ≤ 1 := fun r => (hx _).2
  have hbase := liftedPinnedBranchSum_eq_crossDetailValue_mul
    (intermediateLiftedCoordEquiv α σ hq) lev e A p a
    (intermediatePinEps α σ ε) hp0 hp1
  rw [hbase]
  congr 1
  calc
    (∏ i : Fin (intermediateQP σ),
        liftedRho (intermediatePinEps α σ ε i) (p i))
        = ∏ i : Fin (intermediateQP σ),
            liftedRho (intermediatePinEps α σ ε i)
              (x.ofLp ((intermediateCoordEquiv α σ).symm (Sum.inl i))) := by
          refine Finset.prod_congr rfl ?_
          intro i _
          simp [p, intermediateLiftedCoordEquiv_symm_inl]
    _ = inactiveProduct σ ε (alphaInactiveVec α x) :=
          product_liftedRho_pinned_eq_inactiveProduct α σ ε x

end LipschitzNN
