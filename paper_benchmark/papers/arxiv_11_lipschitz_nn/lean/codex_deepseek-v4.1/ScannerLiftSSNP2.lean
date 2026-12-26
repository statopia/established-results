import ScannerLiftNet
import ScannerLiftSSNP

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-- Tail families after prefixing a layer are contained in the unprefixed tail family. -/
lemma tailFamily_prefixLayer_subset {α β γ : Type} {iα : Fintype α} {iβ : Fintype β}
    {iγ : Fintype γ} (L : ILayer α β) (net : IActNet β iβ γ iγ)
    (prev : Finset (Finset α)) :
    IActNet.tailFamily (prefixLayer iα iβ iγ L net) prev ⊆
      IActNet.tailFamily net (Finset.univ : Finset (Finset β)) := by
  classical
  cases net with
  | id β iβ =>
      simp [prefixLayer, IActNet.tailFamily]
  | relu iβ' iμ iγ' L₂ rest =>
      letI : Fintype β := iβ
      letI : Fintype _ := iμ
      letI : Fintype γ := iγ
      simp only [prefixLayer, IActNet.tailFamily]
      exact tailFamily_mono rest (iAdmissibleSets_comp_subset L₂ L)

lemma tailFamily_chainBlock_subset {S : Type} [Fintype S]
    (A B : SigBlock S) :
    letI : Fintype A.μ := A.iμ
    letI : Fintype B.μ := B.iμ
    IActNet.tailFamily (chainBlock A.block B.block).hidden
        (Finset.univ : Finset (Finset S)) ⊆
      IActNet.tailFamily B.block.hidden (Finset.univ : Finset (Finset S)) := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  unfold chainBlock
  rw [tailFamily_comp]
  exact tailFamily_prefixLayer_subset BA.out BB.hidden _

/-- Composition of two certified lifted blocks. -/
noncomputable def BoundedSig.chain {S : Type} [Fintype S] [DecidableEq S]
    {A B : SigBlock S} (hA : BoundedSig A) (hB : BoundedSig B) :
    BoundedSig (A.chain B) := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  have hprev : (Finset.univ : Finset (Finset S)).Nonempty :=
    ⟨∅, Finset.mem_univ _⟩
  have hAout : iAdmissibleSets BA.out = Finset.univ := by
    simpa [SigBlock.outAllAdmissible, SigBlock] using hA.out_all
  let pre : IActNet μA iμA μB iμB :=
    prefixLayer inferInstance inferInstance inferInstance BA.out BB.hidden
  have hPre : IActNet.IFineBoundOne pre
      (IActNet.tailFamily BA.hidden (Finset.univ : Finset (Finset S))) hB.bound := by
    have h := IActNet.IFineBoundOne.prefixLayer (α := μA) (β := S) (γ := μB)
      BA.out BB.hidden
      (IActNet.tailFamily_nonempty BA.hidden (Finset.univ : Finset (Finset S)) hprev)
      (by norm_num) hA.out_bound hAout hB.hidden_fine
    simpa [pre] using h
  have hFine : IActNet.IFineBoundOne
      (IActNet.comp BA.hidden pre)
      (Finset.univ : Finset (Finset S)) (hA.bound * hB.bound) := by
    have h := IActNet.IFineBoundOne.comp BA.hidden pre
      (Finset.univ : Finset (Finset S)) hA.hidden_fine hPre
    simpa [mul_assoc] using h
  have htSub : IActNet.tailFamily (chainBlock BA BB).hidden
      (Finset.univ : Finset (Finset S)) ⊆
      IActNet.tailFamily BB.hidden (Finset.univ : Finset (Finset S)) := by
    simpa [SigBlock.mk, SigBlock.block, SigBlock.iμ] using
      (tailFamily_chainBlock_subset
        ({ μ := μA, iμ := iμA, block := BA } : SigBlock S)
        ({ μ := μB, iμ := iμB, block := BB } : SigBlock S))
  have hOut : IBoundOn BB.out
      (IActNet.tailFamily (chainBlock BA BB).hidden (Finset.univ : Finset (Finset S))) 1 :=
    IBoundOn.mono BB.out htSub hB.out_bound
  refine {
    bound := hA.bound * hB.bound
    one_le_bound := by nlinarith [hA.one_le_bound, hB.one_le_bound]
    hidden_fine := ?_
    out_bound := ?_
    out_all := ?_
  }
  · simpa [SigBlock.chain, SigBlock.block, SigBlock.iμ, chainBlock, pre] using hFine
  · simpa [SigBlock.chain, SigBlock.block, SigBlock.iμ, chainBlock] using hOut
  · simpa [SigBlock.outAllAdmissible, SigBlock.chain, SigBlock.block, SigBlock.iμ, chainBlock]
      using hB.out_all

/-- A certified lifted scanner block: the block together with its bounded-signature proof. -/
structure CertifiedSig (S : Type) [Fintype S] where
  block : SigBlock S
  cert : BoundedSig block

namespace CertifiedSig

noncomputable def chain {S : Type} [Fintype S] [DecidableEq S]
    (A B : CertifiedSig S) : CertifiedSig S where
  block := A.block.chain B.block
  cert := A.cert.chain B.cert

noncomputable def chainList {S : Type} [Fintype S] [DecidableEq S]
    (A : CertifiedSig S) : List (CertifiedSig S) → CertifiedSig S
  | [] => A
  | B :: Bs => chainList (A.chain B) Bs

lemma chainList_block {S : Type} [Fintype S] [DecidableEq S]
    (A : CertifiedSig S) (Bs : List (CertifiedSig S)) :
    (CertifiedSig.chainList A Bs).block =
      Scan.chainList A.block (Bs.map CertifiedSig.block) := by
  induction Bs generalizing A with
  | nil => simp [CertifiedSig.chainList, Scan.chainList]
  | cons B Bs ih =>
      simp only [CertifiedSig.chainList, List.map_cons, CertifiedSig.chain, Scan.chainList]
      exact ih (A.chain B)

lemma chainList_bound {S : Type} [Fintype S] [DecidableEq S]
    (A : CertifiedSig S) (Bs : List (CertifiedSig S)) :
    (CertifiedSig.chainList A Bs).cert.bound =
      A.cert.bound * (Bs.map (fun C => C.cert.bound)).prod := by
  induction Bs generalizing A with
  | nil => simp [CertifiedSig.chainList]
  | cons B Bs ih =>
      calc
        (CertifiedSig.chainList A (B :: Bs)).cert.bound
            = (CertifiedSig.chainList (A.chain B) Bs).cert.bound := rfl
        _ = (A.chain B).cert.bound * (Bs.map (fun C => C.cert.bound)).prod := ih (A.chain B)
        _ = (A.cert.bound * B.cert.bound) *
              (Bs.map (fun C => C.cert.bound)).prod := by
              simp [CertifiedSig.chain, BoundedSig.chain]
        _ = A.cert.bound * ((B :: Bs).map (fun C => C.cert.bound)).prod := by
              simp only [List.map_cons, List.prod_cons]
              ring

end CertifiedSig

/-- Certificate for the identity signature block. -/
noncomputable def boundedSig_idSig (S : Type) [Fintype S] [DecidableEq S] :
    BoundedSig (idSig S) := by
  classical
  refine {
    bound := 1
    one_le_bound := by norm_num
    hidden_fine := ?_
    out_bound := ?_
    out_all := idSig_outAllAdmissible S
  }
  · change IActNet.IFineBoundOne (IActNet.id S inferInstance)
      (Finset.univ : Finset (Finset S)) 1
    exact IActNet.IFineBoundOne.id S inferInstance _
  · change IBoundOn (ILayer.id S)
      (IActNet.tailFamily (IActNet.id S inferInstance)
        (Finset.univ : Finset (Finset S))) 1
    intro Sset T hS hT
    have hne : (Finset.univ : Finset (Finset S)).Nonempty := ⟨∅, Finset.mem_univ _⟩
    have hle := iSubmatrixNorm_le_iLayerFactor (ILayer.id S) Sset T hS
      (Finset.univ : Finset (Finset S)) hne hT
    have hnf := ILayer.iLayerFactor_le_normFactor (ILayer.id S)
      (Finset.univ : Finset (Finset S)) hne
    simpa [ILayer.normFactor_id] using hle.trans hnf

@[simp] lemma BoundedSig.bound_cast {S : Type} [Fintype S] {A B : SigBlock S}
    (h : A = B) (C : BoundedSig A) : (h ▸ C).bound = C.bound := by
  subst h
  rfl

noncomputable def BoundedSig.cast {S : Type} [Fintype S] {A B : SigBlock S}
    (h : A = B) (C : BoundedSig A) : BoundedSig B :=
  h ▸ C

@[simp] lemma BoundedSig.cast_bound {S : Type} [Fintype S] {A B : SigBlock S}
    (h : A = B) (C : BoundedSig A) : (BoundedSig.cast h C).bound = C.bound := by
  subst h
  rfl

@[simp] lemma BoundedSig.chain_bound {S : Type} [Fintype S] [DecidableEq S]
    {A B : SigBlock S} (C : BoundedSig A) (D : BoundedSig B) :
    (C.chain D).bound = C.bound * D.bound := rfl

/-! ## Certified lifted geometric, reset, insertion, and coefficient blocks -/

noncomputable def liftedGeomStepBounded {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) :
    BoundedSig (liftSig P (geomStep lev q a)) := by
  classical
  unfold geomStep
  exact liftedTentBounded (P := P) (idxY q (decide (a.val % 2 = 1)))
    (outerX q) (idxY_ne_outerX q q _) (Real.sqrt (coordH lev q.succ))
    (tentMid (coordH lev q.succ) a.val) (coordH lev q.succ)

noncomputable def liftedGeomRunBounded {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    BoundedSig (liftSig P (geomRun lev q N hN))
  | 0, _ => by
      letI : DecidableEq (CrossIdx m) := inferInstance
      letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
      exact BoundedSig.cast (liftSig_id P (CrossIdx m)).symm
        (boundedSig_idSig (P ⊕ CrossIdx m))
  | N + 1, hN => by
      letI : DecidableEq (CrossIdx m) := inferInstance
      letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
      let hNle : N ≤ 2 ^ lev q.succ := Nat.le_of_succ_le hN
      let A := geomRun lev q N hNle
      let B := geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩
      let c : BoundedSig ((liftSig P A).chain (liftSig P B)) :=
        (liftedGeomRunBounded (P := P) lev q N hNle).chain
        (liftedGeomStepBounded (P := P) lev q ⟨N, Nat.lt_of_succ_le hN⟩)
      exact BoundedSig.cast (liftSig_chain P (CrossIdx m) A B) c

lemma liftedGeomStepBounded_bound_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) :
    (liftedGeomStepBounded (P := P) lev q a).bound ≤
      Real.exp (coordH lev q.succ) := by
  classical
  have hsqrt : Real.sqrt 1 ≤ Real.sqrt (1 + (Real.sqrt (coordH lev q.succ)) ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (Real.sqrt (coordH lev q.succ))]
  have hbound :
      (liftedGeomStepBounded (P := P) lev q a).bound =
        Real.sqrt (1 + (Real.sqrt (coordH lev q.succ)) ^ 2) := by
    simp [liftedGeomStepBounded, geomStep, liftedTentBounded, liftBoundedSig]
  rw [hbound]
  have hsq : (Real.sqrt (coordH lev q.succ)) ^ 2 = coordH lev q.succ :=
    Real.sq_sqrt (coordH_nonneg lev q.succ)
  rw [hsq]
  exact sqrt_one_add_le_exp (coordH_nonneg lev q.succ)

lemma liftedGeomRunBounded_bound_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    (liftedGeomRunBounded (P := P) lev q N hN).bound ≤
      Real.exp ((N : ℝ) * coordH lev q.succ)
  | 0, _ => by
      letI : DecidableEq (CrossIdx m) := inferInstance
      letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
      apply le_of_eq
      rw [show liftedGeomRunBounded (P := P) lev q 0 (Nat.zero_le _) =
          BoundedSig.cast (liftSig_id P (CrossIdx m)).symm
            (boundedSig_idSig (P ⊕ CrossIdx m)) by rfl]
      rw [BoundedSig.cast_bound]
      simp [boundedSig_idSig]
  | N + 1, hN => by
      letI : DecidableEq (CrossIdx m) := inferInstance
      letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
      let hNle : N ≤ 2 ^ lev q.succ := Nat.le_of_succ_le hN
      have hchain : (liftedGeomRunBounded (P := P) lev q (N + 1) hN).bound =
          (liftedGeomRunBounded (P := P) lev q N hNle).bound *
            (liftedGeomStepBounded (P := P) lev q ⟨N, Nat.lt_of_succ_le hN⟩).bound := by
        rw [show liftedGeomRunBounded (P := P) lev q (N + 1) hN =
            BoundedSig.cast (liftSig_chain P (CrossIdx m)
              (geomRun lev q N hNle) (geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩))
              ((liftedGeomRunBounded (P := P) lev q N hNle).chain
                (liftedGeomStepBounded (P := P) lev q ⟨N, Nat.lt_of_succ_le hN⟩)) by rfl]
        simp
      have hrec := liftedGeomRunBounded_bound_le (P := P) lev q N hNle
      have hstep := liftedGeomStepBounded_bound_le (P := P) lev q
        ⟨N, Nat.lt_of_succ_le hN⟩
      have hrec0 : 0 ≤ (liftedGeomRunBounded (P := P) lev q N hNle).bound := by
        have := (liftedGeomRunBounded (P := P) lev q N hNle).one_le_bound
        linarith
      rw [hchain]
      calc
        (liftedGeomRunBounded (P := P) lev q N hNle).bound *
            (liftedGeomStepBounded (P := P) lev q ⟨N, Nat.lt_of_succ_le hN⟩).bound
            ≤ Real.exp ((N : ℝ) * coordH lev q.succ) *
                Real.exp (coordH lev q.succ) :=
              mul_le_mul hrec hstep
                (by
                  have h1 := (liftedGeomStepBounded (P := P) lev q
                    ⟨N, Nat.lt_of_succ_le hN⟩).one_le_bound
                  linarith)
                (Real.exp_nonneg _)
        _ = Real.exp (((N + 1 : ℕ) : ℝ) * coordH lev q.succ) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring

noncomputable def liftedGeomBlockBounded {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    BoundedSig (liftSig P (geomBlock lev q)) :=
  liftedGeomRunBounded (P := P) lev q (2 ^ lev q.succ) (le_refl _)

lemma liftedGeomBlockBounded_bound_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (liftedGeomBlockBounded (P := P) lev q).bound ≤ Real.exp 1 := by
  have h := liftedGeomRunBounded_bound_le (P := P) lev q
    (2 ^ lev q.succ) (le_refl _)
  have hmul : ((2 ^ lev q.succ : ℕ) : ℝ) * coordH lev q.succ = 1 := by
    rw [Nat.cast_pow]
    exact two_pow_mul_coordH lev q.succ
  rw [hmul] at h
  simpa [liftedGeomBlockBounded] using h

noncomputable def liftedResetBlockBounded {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) :
    BoundedSig (liftSig P (resetBlock lev A a)) := by
  letI : DecidableEq (CrossIdx m) := inferInstance
  letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
  let η := cellParity a
  unfold resetBlock
  let c := (liftedVecResetBounded (P := P) (idxP η) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_P q η) (resetR lev A) (resetBeta lev a)).chain
    (liftedVecResetBounded (P := P) (idxN η) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a))
  exact BoundedSig.cast (liftSig_chain P (CrossIdx m)
    (resetP lev A η a) (resetN lev A η a)) c

lemma liftedResetBlockBounded_bound_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) :
    (liftedResetBlockBounded (P := P) lev A a).bound ≤
      Real.exp (outerResetExp lev A) := by
  letI : DecidableEq (CrossIdx m) := inferInstance
  letI : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
  have hbound : (liftedResetBlockBounded (P := P) lev A a).bound =
      1 + (Rstar (resetR lev A)) ^ 2 := by
    rw [show liftedResetBlockBounded (P := P) lev A a =
        BoundedSig.cast (liftSig_chain P (CrossIdx m)
          (resetP lev A (cellParity a) a) (resetN lev A (cellParity a) a))
          ((liftedVecResetBounded (P := P) (idxP (cellParity a)) (outerX (m := m))
              outerX_injective (fun q => outerX_ne_P q (cellParity a))
              (resetR lev A) (resetBeta lev a)).chain
            (liftedVecResetBounded (P := P) (idxN (cellParity a)) (outerX (m := m))
              outerX_injective (fun q => outerX_ne_N q (cellParity a))
              (resetR lev A) (resetBeta lev a))) by rfl]
    simp [BoundedSig.chain, liftedVecResetBounded, liftBoundedSig, BoundedSig.cast_bound]
    rw [← sq, Real.sq_sqrt (by positivity)]
  rw [hbound]
  simpa [add_comm] using Real.add_one_le_exp ((Rstar (resetR lev A)) ^ 2)

noncomputable def liftedInsertBlockBounded {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    BoundedSig (liftSig P (insertBlock lev e a a0)) := by
  classical
  let η := cellParity a
  by_cases h : 0 ≤ e a a0
  · let C := liftedMaskedBounded (P := P) (idxP η) (idxX 0)
      (idxP_ne_idxX0 (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_P q (cellParity a)) outerX_ne_X0
      (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
      (insertM lev a (e a a0)) (resetBeta lev a)
    have hEq : insertBlock lev e a a0 =
        maskedSig (idxP η) (idxX 0) (idxP_ne_idxX0 η)
          (outerX (m := m)) outerX_injective
          (fun q => outerX_ne_P q η) outerX_ne_X0
          (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
          (insertM lev a (e a a0)) (resetBeta lev a) := by
      simp [insertBlock, h, η]
    exact BoundedSig.cast (congrArg (liftSig P) hEq).symm C
  · let C := liftedMaskedBounded (P := P) (idxN η) (idxX 0)
      (idxN_ne_idxX0 (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q (cellParity a)) outerX_ne_X0
      (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
      (insertM lev a (e a a0)) (resetBeta lev a)
    have hEq : insertBlock lev e a a0 =
        maskedSig (idxN η) (idxX 0) (idxN_ne_idxX0 η)
          (outerX (m := m)) outerX_injective
          (fun q => outerX_ne_N q η) outerX_ne_X0
          (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
          (insertM lev a (e a a0)) (resetBeta lev a) := by
      simp [insertBlock, h, η]
    exact BoundedSig.cast (congrArg (liftSig P) hEq).symm C

lemma liftedInsertBlockBounded_bound_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (liftedInsertBlockBounded (P := P) lev e a a0).bound ≤
      Real.exp (insertExp lev a (e a a0)) := by
  classical
  have heq : 1 + insertExp lev a (e a a0) =
      1 + (insertC lev (e a a0)) ^ 2 +
        ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2 := by
    unfold insertExp
    ring
  have hbound : (liftedInsertBlockBounded (P := P) lev e a a0).bound =
      Real.sqrt (1 + (MaskR (insertC lev (e a a0))
        (insertM lev a (e a a0))) ^ 2) := by
    classical
    by_cases h : 0 ≤ e a a0
    · unfold liftedInsertBlockBounded
      rw [dif_pos h]
      rw [BoundedSig.cast_bound]
      simp [liftedMaskedBounded, liftBoundedSig, MaskR]
    · unfold liftedInsertBlockBounded
      rw [dif_neg h]
      rw [BoundedSig.cast_bound]
      simp [liftedMaskedBounded, liftBoundedSig, MaskR]
  rw [hbound, MaskR_sq]
  have hrew : (insertC lev (e a a0)) ^ 2 +
      ∑ j : Fin m, (insertM lev a (e a a0) j) ^ 2 = insertExp lev a (e a a0) := by
    linarith
  rw [hrew]
  exact sqrt_one_add_le_exp (insertExp_nonneg lev a (e a a0))

end Scan

end LipschitzNN
