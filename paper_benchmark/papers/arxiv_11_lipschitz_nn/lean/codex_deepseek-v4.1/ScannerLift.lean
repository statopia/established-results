import ScannerScalar
import IndexedSumMap
import ParallelAct

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

abbrev LiftedBranch (m q : ℕ) := Branch m × Parity q

lemma card_parity_lifted (q : ℕ) : Fintype.card (Parity q) = 2 ^ q := by
  simp [Parity]

lemma card_branch (m : ℕ) : Fintype.card (Branch m) = 2 ^ (m + 1) := by
  unfold Branch
  rw [Fintype.card_sum, card_parity_lifted, pow_succ]
  ring

lemma card_liftedBranch (m q : ℕ) :
    Fintype.card (LiftedBranch m q) = 2 ^ (m + 1 + q) := by
  unfold LiftedBranch
  calc
    Fintype.card (Branch m × Parity q)
        = Fintype.card (Branch m) * Fintype.card (Parity q) :=
          Fintype.card_prod (Branch m) (Parity q)
    _ = 2 ^ (m + 1) * 2 ^ q := by rw [card_branch, card_parity_lifted]
    _ = 2 ^ (m + 1 + q) := (pow_add (2 : ℕ) (m + 1) q).symm

noncomputable def liftedRho (b : Bool) (t : ℝ) : ℝ := if b then t else 1 - t

lemma liftedRho_nonneg {b : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ liftedRho b t := by
  cases b <;> simp [liftedRho] <;> linarith

lemma liftedRho_le_one {b : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    liftedRho b t ≤ 1 := by
  cases b <;> simp [liftedRho] <;> linarith

lemma liftedRho_false_add_true (t : ℝ) :
    liftedRho false t + liftedRho true t = 1 := by
  simp [liftedRho]

lemma sum_parity_prod_liftedRho {q : ℕ} (v : Fin q → ℝ)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) :
    (∑ ε : Parity q, ∏ i : Fin q, liftedRho (ε i) (v i)) = 1 := by
  induction q with
  | zero =>
      classical
      rw [Fintype.sum_unique]
      simp
  | succ q ih =>
      classical
      let e : Parity (q + 1) ≃ Bool × Parity q :=
        { toFun := fun ε => (ε 0, fun i : Fin q => ε i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun ε => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            rcases p with ⟨b, ε⟩
            apply Prod.ext
            · simp
            · funext i
              simp }
      calc
        (∑ ε : Parity (q + 1), ∏ i : Fin (q + 1), liftedRho (ε i) (v i))
            = ∑ p : Bool × Parity q,
                ∏ i : Fin (q + 1), liftedRho ((e.symm p) i) (v i) := by
              exact (Equiv.sum_comp e.symm
                (fun ε : Parity (q + 1) => ∏ i : Fin (q + 1), liftedRho (ε i) (v i))).symm
        _ = ∑ b : Bool, ∑ ε : Parity q,
              liftedRho b (v 0) * ∏ i : Fin q, liftedRho (ε i) (v i.succ) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl ?_
              intro b _
              refine Finset.sum_congr rfl ?_
              intro ε _
              rw [Fin.prod_univ_succ]
              simp [e]
        _ = ∑ b : Bool, liftedRho b (v 0) *
              (∑ ε : Parity q, ∏ i : Fin q, liftedRho (ε i) (v i.succ)) := by
              refine Finset.sum_congr rfl ?_
              intro b _
              rw [Finset.mul_sum]
        _ = (∑ b : Bool, liftedRho b (v 0)) *
              ∑ ε : Parity q, ∏ i : Fin q, liftedRho (ε i) (v i.succ) := by
              rw [Finset.sum_mul]
        _ = 1 := by
              have hb : (∑ b : Bool, liftedRho b (v 0)) = 1 := by
                rw [Fintype.sum_bool]
                simp [liftedRho]
              rw [hb]
              have htail := ih (fun i : Fin q => v i.succ)
                (fun i => hv0 i.succ) (fun i => hv1 i.succ)
              rw [htail, one_mul]

noncomputable def initILayer {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) :
    ILayer (Fin d) (Fin q ⊕ Fin (m + 1)) where
  W := Matrix.of fun out inp =>
    match out with
    | Sum.inl p => if inp = coordEquiv.symm (Sum.inl p) then 1 else 0
    | Sum.inr i => if inp = coordEquiv.symm (Sum.inr i) then 1 else 0
  b := 0

lemma initILayer_apply {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) (x : Fin d → ℝ) :
    (initILayer (m := m) coordEquiv).apply x =
      Sum.elim (fun p => x (coordEquiv.symm (Sum.inl p)))
        (fun i => x (coordEquiv.symm (Sum.inr i))) := by
  funext out
  rcases out with p | i
  · simp [initILayer, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  · simp [initILayer, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

noncomputable def activeFactor {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (z : CrossIdx m → ℝ) (g : Branch m) : Fin (m + 1) → ℝ :=
  scanNormFactorVal lev A z g

noncomputable def liftedFactor {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (zInactive : Fin q → ℝ) (zScan : CrossIdx m → ℝ)
    (b : LiftedBranch m q) (j : Fin d) : ℝ :=
  match coordEquiv j with
  | Sum.inl p => liftedRho (b.2 p) (zInactive p)
  | Sum.inr i => activeFactor lev A zScan b.1 i

noncomputable def crossFactorTarget {m : ℕ} (g : Branch m) (i : Fin (m + 1)) :
    CrossIdx m :=
  match g with
  | Sum.inl η => Fin.cases (idxP η) (fun r => idxY r (η r)) i
  | Sum.inr η => Fin.cases (idxN η) (fun r => idxY r (η r)) i

noncomputable def crossFactorScale {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (g : Branch m) (i : Fin (m + 1)) : ℝ :=
  match g with
  | Sum.inl _ => Fin.cases (1 / A) (fun r => 1 / geomB lev r) i
  | Sum.inr _ => Fin.cases (1 / A) (fun r => 1 / geomB lev r) i

lemma crossFactorTarget_scale_apply {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (z : CrossIdx m → ℝ) (g : Branch m) (i : Fin (m + 1)) :
    crossFactorScale lev A g i * z (crossFactorTarget g i) =
      activeFactor lev A z g i := by
  rcases g with η | η <;>
    induction i using Fin.cases with
    | zero =>
        simp [crossFactorScale, crossFactorTarget, activeFactor, scanNormFactorVal]
        rw [div_eq_mul_inv]
        ring
    | succ r =>
        simp [crossFactorScale, crossFactorTarget, activeFactor, scanNormFactorVal]
        rw [div_eq_mul_inv]
        ring

noncomputable def liftedFactorILayer {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    ILayer (Fin q ⊕ CrossIdx m) (LiftedBranch m q × Fin d) where
  W := Matrix.of fun out inp =>
    let b := out.1
    let j := out.2
    match coordEquiv j with
    | Sum.inl p =>
        match inp with
        | Sum.inl r =>
            if r = p then (if b.2 p then (1 : ℝ) else -1) else 0
        | Sum.inr _ => 0
    | Sum.inr i =>
        match inp with
        | Sum.inl _ => 0
        | Sum.inr idx =>
            if idx = crossFactorTarget b.1 i then crossFactorScale lev A b.1 i else 0
  b := fun out =>
    let b := out.1
    let j := out.2
    match coordEquiv j with
    | Sum.inl p => if b.2 p then 0 else 1
    | Sum.inr _ => 0

lemma liftedFactorILayer_apply {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (zInactive : Fin q → ℝ) (zScan : CrossIdx m → ℝ)
    (out : LiftedBranch m q × Fin d) :
    (liftedFactorILayer (m := m) coordEquiv lev A).apply
        (Sum.elim zInactive zScan) out =
      liftedFactor coordEquiv lev A zInactive zScan out.1 out.2 := by
  classical
  rcases out with ⟨⟨g, eps⟩, j⟩
  rcases hcoord : coordEquiv j with p | i
  · simp only [liftedFactorILayer, ILayer.apply, liftedFactor, hcoord, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hleft : (∑ r : Fin q,
        (if r = p then (if eps p then (1 : ℝ) else -1) else 0) * zInactive r) =
        (if eps p then zInactive p else -zInactive p) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    have hright : (∑ _idx : CrossIdx m, (0 : ℝ) * zScan _idx) = 0 := by simp
    rw [hleft, hright, add_zero, liftedRho]
    split_ifs <;> ring
  · simp only [liftedFactorILayer, ILayer.apply, liftedFactor, hcoord, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hleft : (∑ _p : Fin q, (0 : ℝ) * zInactive _p) = 0 := by simp
    have hright : (∑ idx : CrossIdx m,
        (if idx = crossFactorTarget g i then crossFactorScale lev A g i else 0) *
          zScan idx) =
        crossFactorScale lev A g i * zScan (crossFactorTarget g i) := by
      rw [Finset.sum_eq_single (crossFactorTarget g i)]
      · simp
      · intro idx _ hidx
        simp [hidx]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hleft, hright, zero_add]
    simp only [activeFactor]
    have hs := crossFactorTarget_scale_apply lev A zScan g i
    simpa [crossFactorTarget, crossFactorScale] using hs

noncomputable def liftedNormLayer {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    Layer (Fintype.card (LiftedBranch m q) * d)
      (Fintype.card (Fin q ⊕ CrossIdx m)) := by
  classical
  let eOut := Fintype.equivFin (Fin q ⊕ CrossIdx m)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let eFac : (LiftedBranch m q × Fin d) ≃
      Fin (Fintype.card (LiftedBranch m q) * d) :=
    (Equiv.prodCongr eb (Equiv.refl (Fin d))).trans finProdFinEquiv
  exact (liftedFactorILayer (m := m) coordEquiv lev A).toFinLayer eOut eFac

lemma liftedNormLayer_apply {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (zInactive : Fin q → ℝ) (zScan : CrossIdx m → ℝ) :
    (liftedNormLayer (m := m) coordEquiv lev A).apply
        (reindexVec (Fintype.equivFin (Fin q ⊕ CrossIdx m))
          (Sum.elim zInactive zScan)) =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun j : Fin d =>
          liftedFactor coordEquiv lev A zInactive zScan
            ((Fintype.equivFin (LiftedBranch m q)).symm gIdx) j) := by
  classical
  let eb := Fintype.equivFin (LiftedBranch m q)
  let eFac : (LiftedBranch m q × Fin d) ≃
      Fin (Fintype.card (LiftedBranch m q) * d) :=
    (Equiv.prodCongr eb (Equiv.refl (Fin d))).trans finProdFinEquiv
  unfold liftedNormLayer
  dsimp only
  rw [ILayer.reindex_apply, unindexVec_reindex]
  funext row
  rw [blockJoin]
  have hsymm : (((Fintype.equivFin (LiftedBranch m q)).prodCongr
        (Equiv.refl (Fin d))).trans finProdFinEquiv).symm row =
      (eb.symm (finProdFinEquiv.symm row).1, (finProdFinEquiv.symm row).2) := by
    ext <;> simp [eb]
  simp only [liftedFactorILayer_apply, reindexVec, hsymm]
  simp [eb]

noncomputable def liftedScanIAct {m q : ℕ} (B : SigBlock (CrossIdx m)) :
    IActNet (Fin q ⊕ Fin (m + 1)) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance := by
  letI : Fintype B.μ := B.iμ
  let initNet : IActNet (Fin q ⊕ Fin (m + 1)) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.relu inferInstance inferInstance inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m))
      (IActNet.id (Fin q ⊕ CrossIdx m) inferInstance)
  let blockNet : IActNet (Fin q ⊕ CrossIdx m) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.append (IActNet.sumMap (P := Fin q) B.block.hidden) inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)
  exact IActNet.comp initNet blockNet

lemma liftedScanIAct_eval {m q : ℕ} (B : SigBlock (CrossIdx m))
    (p : Fin q → ℝ) (a : Fin (m + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (hB : ∀ u, 0 ≤ B.evalVec (crossInitState a) u) :
    IActNet.evalVec (liftedScanIAct (m := m) (q := q) B) (Sum.elim p a) =
      Sum.elim p (B.evalVec (crossInitState a)) := by
  classical
  letI : Fintype B.μ := B.iμ
  unfold liftedScanIAct
  simp only [IActNet.evalVec_comp]
  have hinit : IActNet.evalVec
      (IActNet.relu (α := Fin q ⊕ Fin (m + 1)) (μ := Fin q ⊕ CrossIdx m)
        (β := Fin q ⊕ CrossIdx m) inferInstance inferInstance inferInstance
        (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m))
        (IActNet.id (Fin q ⊕ CrossIdx m) inferInstance)) (Sum.elim p a) =
      Sum.elim p (crossInitState a) := by
    simp only [IActNet.evalVec_relu, IActNet.evalVec_id, ILayer.blockDiag_apply,
      irelu, Pi.zero_apply, crossInitLayer_apply]
    funext u
    rcases u with p0 | s0
    · simp [irelu, hp p0]
    · simp [irelu, crossInitState_nonneg (hx := ha) s0]
  rw [hinit]
  rw [IActNet.evalVec_append, IActNet.evalVec_sumMap _ _ _ hp]
  rw [ILayer.blockDiag_apply]
  funext u
  rcases u with p0 | s0
  · simp [irelu, hp p0]
  · have hnonneg : 0 ≤
        B.block.out.apply (B.block.hidden.evalVec (crossInitState a)) s0 := by
      have h := hB s0
      simpa [SigBlock.evalVec, IActBlock.evalVec] using h
    simp [irelu, Sum.elim_inr, ILayer.id_apply, SigBlock.evalVec,
      IActBlock.evalVec, hnonneg]

noncomputable def liftedProdNet (d m q B : ℕ) (hd : 2 ≤ d) : Net
    (Fintype.card (LiftedBranch m q) * d)
    (Fintype.card (LiftedBranch m q) * 1) :=
  (ActNet.par (Fintype.card (LiftedBranch m q)) (prodNet d B hd)).toNet

noncomputable def liftedReadoutLayer {m q : ℕ} (A : ℝ) :
    Layer 1 (Fintype.card (LiftedBranch m q) * 1) where
  W := Matrix.of fun _ col =>
    let eb := Fintype.equivFin (LiftedBranch m q)
    let gIdx := (finProdFinEquiv.symm col).1
    scanSign A ((eb.symm gIdx).1)
  b := 0

lemma liftedReadoutLayer_apply {m q : ℕ} (A : ℝ)
    (y : Fin (Fintype.card (LiftedBranch m q) * 1) → ℝ) :
    (liftedReadoutLayer (m := m) (q := q) A).apply y 0 =
      ∑ b : LiftedBranch m q, scanSign A (b.1) *
        y (finProdFinEquiv (Fintype.equivFin (LiftedBranch m q) b, (0 : Fin 1))) := by
  classical
  let eb := Fintype.equivFin (LiftedBranch m q)
  simp only [liftedReadoutLayer, Layer.apply, Matrix.mulVec, dotProduct, Pi.add_apply,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  change (∑ col : Fin (Fintype.card (LiftedBranch m q) * 1),
      scanSign A ((eb.symm (finProdFinEquiv.symm col).1).1) * y col) = _
  let N := Fintype.card (LiftedBranch m q)
  let F : Fin N → ℝ := fun gIdx =>
    scanSign A ((eb.symm gIdx).1) * y (finProdFinEquiv (gIdx, (0 : Fin 1)))
  have hleft : (∑ col : Fin (N * 1),
      scanSign A ((eb.symm (finProdFinEquiv.symm col).1).1) * y col) =
      ∑ gIdx : Fin N, F gIdx := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin N × Fin 1 => F p.1)
      (fun col : Fin (N * 1) =>
        scanSign A ((eb.symm (finProdFinEquiv.symm col).1).1) * y col)
      (by rintro ⟨gIdx, j⟩; fin_cases j; simp [N, F])]
    rw [Fintype.sum_prod_type]
    simp [F]
  have hright : (∑ b : LiftedBranch m q,
      scanSign A (b.1) *
        y (finProdFinEquiv (eb b, (0 : Fin 1)))) =
      ∑ gIdx : Fin N, F gIdx := by
    rw [← Fintype.sum_equiv eb
      (fun b : LiftedBranch m q =>
        scanSign A (b.1) *
          y (finProdFinEquiv (eb b, (0 : Fin 1)))) F]
    intro b
    simp [F]
  rw [hleft, hright]

noncomputable def liftedPinnedReadoutLayer {m q : ℕ} (A : ℝ) (eps : Parity q) :
    Layer 1 (Fintype.card (LiftedBranch m q) * 1) where
  W := Matrix.of fun _ col =>
    let eb := Fintype.equivFin (LiftedBranch m q)
    let b := eb.symm (finProdFinEquiv.symm col).1
    if b.2 = eps then scanSign A b.1 else 0
  b := 0

lemma liftedPinnedReadoutLayer_apply {m q : ℕ} (A : ℝ) (eps : Parity q)
    (y : Fin (Fintype.card (LiftedBranch m q) * 1) → ℝ) :
    (liftedPinnedReadoutLayer (m := m) (q := q) A eps).apply y 0 =
      ∑ b : LiftedBranch m q,
        (if b.2 = eps then scanSign A b.1 else 0) *
          y (finProdFinEquiv (Fintype.equivFin (LiftedBranch m q) b, (0 : Fin 1))) := by
  classical
  let eb := Fintype.equivFin (LiftedBranch m q)
  simp only [liftedPinnedReadoutLayer, Layer.apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Matrix.of_apply, Pi.zero_apply, add_zero]
  change (∑ col : Fin (Fintype.card (LiftedBranch m q) * 1),
      (if (eb.symm (finProdFinEquiv.symm col).1).2 = eps then
        scanSign A (eb.symm (finProdFinEquiv.symm col).1).1 else 0) * y col) = _
  let N := Fintype.card (LiftedBranch m q)
  let F : Fin N → ℝ := fun gIdx =>
    (if (eb.symm gIdx).2 = eps then scanSign A (eb.symm gIdx).1 else 0) *
      y (finProdFinEquiv (gIdx, (0 : Fin 1)))
  have hleft : (∑ col : Fin (N * 1),
      (if (eb.symm (finProdFinEquiv.symm col).1).2 = eps then
        scanSign A (eb.symm (finProdFinEquiv.symm col).1).1 else 0) * y col) =
      ∑ gIdx : Fin N, F gIdx := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin N × Fin 1 => F p.1)
      (fun col : Fin (N * 1) =>
        (if (eb.symm (finProdFinEquiv.symm col).1).2 = eps then
          scanSign A (eb.symm (finProdFinEquiv.symm col).1).1 else 0) * y col)
      (by rintro ⟨gIdx, j⟩; fin_cases j; simp [N, F])]
    rw [Fintype.sum_prod_type]
    simp [F]
  have hright : (∑ b : LiftedBranch m q,
      (if b.2 = eps then scanSign A b.1 else 0) *
        y (finProdFinEquiv (eb b, (0 : Fin 1)))) =
      ∑ gIdx : Fin N, F gIdx := by
    rw [← Fintype.sum_equiv eb
      (fun b : LiftedBranch m q =>
        (if b.2 = eps then scanSign A b.1 else 0) *
          y (finProdFinEquiv (eb b, (0 : Fin 1)))) F]
    intro b
    simp [F]
  rw [hleft, hright]

noncomputable def liftedCoreNet {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d) :
    Net d (Fintype.card (LiftedBranch m q) * 1) := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  exact Net.comp normNet prodAll

lemma liftedCoreNet_eval {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) (B : ℕ) (hd : 2 ≤ d)
    {x : Fin d → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (he : ∀ a a0, |e a a0| ≤ A) :
    Net.evalVec (liftedCoreNet coordEquiv lev e A B hd) x =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun _ : Fin 1 =>
          ActNet.evalVec (prodNet d B hd)
            (fun j : Fin d =>
              liftedFactor coordEquiv lev A
                (fun p => x (coordEquiv.symm (Sum.inl p)))
                ((fullScan lev e A).evalVec
                  (crossInitState (fun i => x (coordEquiv.symm (Sum.inr i)))))
                ((Fintype.equivFin (LiftedBranch m q)).symm gIdx) j) 0) := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let eOut := Fintype.equivFin (Fin q ⊕ CrossIdx m)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let p : Fin q → ℝ := fun i => x (coordEquiv.symm (Sum.inl i))
  let a : Fin (m + 1) → ℝ := fun i => x (coordEquiv.symm (Sum.inr i))
  let z := (fullScan lev e A).evalVec (crossInitState a)
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => hx0 (coordEquiv.symm (Sum.inr i))
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => hx0 (coordEquiv.symm (Sum.inl i))
  have hp_le_one : ∀ i, p i ≤ 1 := fun i => hx1 (coordEquiv.symm (Sum.inl i))
  have hz_nonneg : ∀ u, 0 ≤ z u := by
    dsimp [z]
    exact fullScan_eval lev e he hA.le a ha_nonneg |>.1
  have hinit : reluVec (initLayer.apply x) = reindexVec eIn (Sum.elim p a) := by
    dsimp [initLayer]
    rw [ILayer.reindex_apply, initILayer_apply]
    funext u
    simp only [reindexVec, reluVec, unindexVec, Sum.elim]
    rcases h : eIn.symm u with p0 | a0
    · simp [p, hp_nonneg p0]
    · simp [a, ha_nonneg a0]
  have hscan : Net.evalVec (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
      (reindexVec eIn (Sum.elim p a)) =
      reindexVec eOut (Sum.elim p z) := by
    unfold IActNet.toNet
    have h := IActNet.toNetWith_evalVec (Fin q ⊕ CrossIdx m) inferInstance
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A))
      (ILayer.id (Fin q ⊕ CrossIdx m)) (Sum.elim p a)
    have hin : IActNet.inputEquiv
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)) = eIn := rfl
    rw [hin] at h
    rw [h]
    simp only [ILayer.id_apply, IActNet.evalVec]
    congr 1
    exact liftedScanIAct_eval (m := m) (q := q) (fullScan lev e A) p a
      hp_nonneg ha_nonneg hz_nonneg
  have hscan_run : Net.evalVec scanNet x = reindexVec eOut (Sum.elim p z) := by
    dsimp [scanNet]
    change Net.evalVec (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
      (reluVec (initLayer.apply x)) = _
    rw [hinit, hscan]
  have hnorm : reluVec ((liftedNormLayer (m := m) coordEquiv lev A).apply
      (reindexVec eOut (Sum.elim p z))) =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun j : Fin d =>
          liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) := by
    rw [liftedNormLayer_apply]
    funext row
    simp only [reluVec, blockJoin, liftedFactor]
    have hpos : 0 ≤ liftedFactor coordEquiv lev A p z
        (eb.symm (finProdFinEquiv.symm row).1) (finProdFinEquiv.symm row).2 := by
      rcases hcoord : coordEquiv (finProdFinEquiv.symm row).2 with p0 | i
      · simp only [liftedFactor, hcoord]
        exact liftedRho_nonneg (hp_nonneg p0) (hp_le_one p0)
      · simp only [liftedFactor, hcoord, activeFactor]
        exact scanNormFactorVal_nonneg lev hA hz_nonneg
          (eb.symm (finProdFinEquiv.symm row).1).1 i
    exact max_eq_left hpos
  have hprodEval : Net.evalVec (liftedProdNet (m := m) (q := q) d B hd)
      (blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun j : Fin d =>
          liftedFactor coordEquiv lev A p z (eb.symm gIdx) j)) =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun _ : Fin 1 =>
          ActNet.evalVec (prodNet d B hd)
            (fun j => liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) 0) := by
    dsimp [liftedProdNet]
    rw [ActNet.evalVec_toNet]
    rw [ActNet.evalVec_par]
    funext row
    rw [← finProdFinEquiv.apply_symm_apply row]
    rw [blockJoin_apply, blockJoin_apply]
    have hrow2 : (finProdFinEquiv.symm row).2 = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hrow2]
  have hwith : Net.evalVec (liftedCoreNet coordEquiv lev e A B hd) x =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun _ : Fin 1 =>
          ActNet.evalVec (prodNet d B hd)
            (fun j => liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) 0) := by
    unfold liftedCoreNet
    dsimp only
    change Net.evalVec (Net.comp normNet prodAll) x = _
    rw [Net.evalVec_comp]
    have hnormNet : Net.evalVec normNet x =
        blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
          fun j : Fin d =>
            liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) := by
      dsimp [normNet]
      rw [Net.evalVec_appendLayer]
      change reluVec ((liftedNormLayer (m := m) coordEquiv lev A).apply
        (Net.evalVec scanNet x)) = _
      rw [hscan_run, hnorm]
    rw [hnormNet, hprodEval]
  simpa [p, a, z, eb] using hwith

noncomputable def liftedPinnedDetailNet {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d)
    (eps : Parity q) :
    Net d 1 :=
  Net.comp (liftedCoreNet coordEquiv lev e A B hd)
    (Net.affine (liftedPinnedReadoutLayer (m := m) (q := q) A eps))

noncomputable def liftedDetailNet {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d) :
    Net d 1 := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  let withProd : Net d (Fintype.card (LiftedBranch m q) * 1) :=
    Net.comp normNet prodAll
  exact Net.comp withProd (Net.affine (liftedReadoutLayer (m := m) (q := q) A))

lemma liftedDetailNet_eval {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) (B : ℕ) (hd : 2 ≤ d)
    {x : Fin d → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (he : ∀ a a0, |e a a0| ≤ A) :
    Net.evalVec (liftedDetailNet coordEquiv lev e A B hd) x 0 =
      ∑ b : LiftedBranch m q,
        scanSign A b.1 *
          ActNet.evalVec (prodNet d B hd)
            (fun j : Fin d =>
              liftedFactor coordEquiv lev A
                (fun p => x (coordEquiv.symm (Sum.inl p)))
                ((fullScan lev e A).evalVec
                  (crossInitState (fun i => x (coordEquiv.symm (Sum.inr i)))))
                b j) 0 := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let eOut := Fintype.equivFin (Fin q ⊕ CrossIdx m)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let p : Fin q → ℝ := fun i => x (coordEquiv.symm (Sum.inl i))
  let a : Fin (m + 1) → ℝ := fun i => x (coordEquiv.symm (Sum.inr i))
  let z := (fullScan lev e A).evalVec (crossInitState a)
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  let withProd : Net d (Fintype.card (LiftedBranch m q) * 1) :=
    Net.comp normNet prodAll
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => hx0 (coordEquiv.symm (Sum.inr i))
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => hx0 (coordEquiv.symm (Sum.inl i))
  have hp_le_one : ∀ i, p i ≤ 1 := fun i => hx1 (coordEquiv.symm (Sum.inl i))
  have hz_nonneg : ∀ u, 0 ≤ z u := by
    dsimp [z]
    exact fullScan_eval lev e he hA.le a ha_nonneg |>.1
  have hinit : reluVec (initLayer.apply x) = reindexVec eIn (Sum.elim p a) := by
    dsimp [initLayer]
    rw [ILayer.reindex_apply, initILayer_apply]
    funext u
    simp only [reindexVec, reluVec, unindexVec, Sum.elim]
    rcases h : eIn.symm u with p0 | a0
    · simp [p, hp_nonneg p0]
    · simp [a, ha_nonneg a0]
  have hscan : Net.evalVec (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
      (reindexVec eIn (Sum.elim p a)) =
      reindexVec eOut (Sum.elim p z) := by
    unfold IActNet.toNet
    have h := IActNet.toNetWith_evalVec (Fin q ⊕ CrossIdx m) inferInstance
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A))
      (ILayer.id (Fin q ⊕ CrossIdx m)) (Sum.elim p a)
    have hin : IActNet.inputEquiv
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)) = eIn := rfl
    rw [hin] at h
    rw [h]
    simp only [ILayer.id_apply, IActNet.evalVec]
    congr 1
    exact liftedScanIAct_eval (m := m) (q := q) (fullScan lev e A) p a
      hp_nonneg ha_nonneg hz_nonneg
  have hscan_run : Net.evalVec scanNet x = reindexVec eOut (Sum.elim p z) := by
    dsimp [scanNet]
    change Net.evalVec (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
      (reluVec (initLayer.apply x)) = _
    rw [hinit, hscan]
  have hnorm : reluVec ((liftedNormLayer (m := m) coordEquiv lev A).apply
      (reindexVec eOut (Sum.elim p z))) =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun j : Fin d =>
          liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) := by
    rw [liftedNormLayer_apply]
    funext row
    simp only [reluVec, blockJoin, liftedFactor]
    have hpos : 0 ≤ liftedFactor coordEquiv lev A p z
        (eb.symm (finProdFinEquiv.symm row).1) (finProdFinEquiv.symm row).2 := by
      rcases hcoord : coordEquiv (finProdFinEquiv.symm row).2 with p0 | i
      · simp only [liftedFactor, hcoord]
        exact liftedRho_nonneg (hp_nonneg p0) (hp_le_one p0)
      · simp only [liftedFactor, hcoord, activeFactor]
        exact scanNormFactorVal_nonneg lev hA hz_nonneg
          (eb.symm (finProdFinEquiv.symm row).1).1 i
    exact max_eq_left hpos
  have hprodEval : Net.evalVec (liftedProdNet (m := m) (q := q) d B hd)
      (blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        fun j : Fin d =>
          liftedFactor coordEquiv lev A p z (eb.symm gIdx) j)) =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        ActNet.evalVec (prodNet d B hd)
          (fun j => liftedFactor coordEquiv lev A p z (eb.symm gIdx) j)) := by
    dsimp [liftedProdNet]
    rw [ActNet.evalVec_toNet]
    rw [ActNet.evalVec_par]
  have hwith : Net.evalVec withProd x =
      blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
        ActNet.evalVec (prodNet d B hd)
          (fun j => liftedFactor coordEquiv lev A p z (eb.symm gIdx) j)) := by
    dsimp [withProd]
    rw [Net.evalVec_comp]
    have hnormNet : Net.evalVec normNet x =
        blockJoin (fun gIdx : Fin (Fintype.card (LiftedBranch m q)) =>
          fun j : Fin d =>
            liftedFactor coordEquiv lev A p z (eb.symm gIdx) j) := by
      dsimp [normNet]
      rw [Net.evalVec_appendLayer]
      change reluVec ((liftedNormLayer (m := m) coordEquiv lev A).apply
        (Net.evalVec scanNet x)) = _
      rw [hscan_run, hnorm]
    rw [hnormNet, hprodEval]
  change Net.evalVec (liftedDetailNet coordEquiv lev e A B hd) x 0 = _
  unfold liftedDetailNet
  dsimp only
  change Net.evalVec (Net.comp withProd (Net.affine (liftedReadoutLayer (m := m) (q := q) A))) x 0 = _
  rw [Net.evalVec_comp]
  change (liftedReadoutLayer (m := m) (q := q) A).apply (Net.evalVec withProd x) 0 = _
  rw [hwith, liftedReadoutLayer_apply]
  simp only [blockJoin_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp only [eb, Equiv.symm_apply_apply, p, a, z]

lemma liftedPinnedDetailNet_eval {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) (B : ℕ) (hd : 2 ≤ d)
    (eps : Parity q)
    {x : Fin d → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (he : ∀ a a0, |e a a0| ≤ A) :
    Net.evalVec (liftedPinnedDetailNet coordEquiv lev e A B hd eps) x 0 =
      ∑ b : LiftedBranch m q,
        (if b.2 = eps then scanSign A b.1 else 0) *
          ActNet.evalVec (prodNet d B hd)
            (fun j : Fin d =>
              liftedFactor coordEquiv lev A
                (fun p => x (coordEquiv.symm (Sum.inl p)))
                ((fullScan lev e A).evalVec
                  (crossInitState (fun i => x (coordEquiv.symm (Sum.inr i)))))
                b j) 0 := by
  classical
  let eb := Fintype.equivFin (LiftedBranch m q)
  let p : Fin q → ℝ := fun i => x (coordEquiv.symm (Sum.inl i))
  let a : Fin (m + 1) → ℝ := fun i => x (coordEquiv.symm (Sum.inr i))
  let z := (fullScan lev e A).evalVec (crossInitState a)
  change Net.evalVec (Net.comp (liftedCoreNet coordEquiv lev e A B hd)
      (Net.affine (liftedPinnedReadoutLayer (m := m) (q := q) A eps))) x 0 = _
  rw [Net.evalVec_comp]
  change (liftedPinnedReadoutLayer (m := m) (q := q) A eps).apply
      (Net.evalVec (liftedCoreNet coordEquiv lev e A B hd) x) 0 = _
  rw [liftedCoreNet_eval coordEquiv lev e hA B hd hx0 hx1 he]
  rw [liftedPinnedReadoutLayer_apply]
  simp only [blockJoin_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp [eb, p, a, z]

lemma liftedFactor_bounds {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ)
    {A : ℝ} (hA : 0 < A) (p : Fin q → ℝ) (a : Fin (m + 1) → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ha0 : ∀ i, 0 ≤ a i)
    (he : ∀ a a0, |e a a0| ≤ A) (b : LiftedBranch m q) (j : Fin d) :
    0 ≤ liftedFactor coordEquiv lev A p
        ((fullScan lev e A).evalVec (crossInitState a)) b j ∧
      liftedFactor coordEquiv lev A p
        ((fullScan lev e A).evalVec (crossInitState a)) b j ≤ 1 := by
  classical
  let z := (fullScan lev e A).evalVec (crossInitState a)
  have hz0 : ∀ u, 0 ≤ z u := fullScan_eval lev e he hA.le a ha0 |>.1
  have hP : ∀ η, z (idxP η) ≤ A := fun η => fullScan_P_le lev e he hA.le a ha0 η
  have hN : ∀ η, z (idxN η) ≤ A := fun η => fullScan_N_le lev e he hA.le a ha0 η
  have hY : ∀ (r : Fin m) γ, z (idxY r γ) ≤ geomB lev r := by
    intro r γ
    simpa [geomB] using fullScan_Y_le lev e he hA.le a ha0 r γ
  rcases hcoord : coordEquiv j with p0 | i
  · constructor
    · simp only [liftedFactor, hcoord]
      exact liftedRho_nonneg (hp0 p0) (hp1 p0)
    · simp only [liftedFactor, hcoord]
      exact liftedRho_le_one (hp0 p0) (hp1 p0)
  · constructor
    · simp only [liftedFactor, hcoord, activeFactor]
      exact scanNormFactorVal_nonneg lev hA hz0 b.1 i
    · simp only [liftedFactor, hcoord, activeFactor]
      exact scanNormFactorVal_le_one lev hA hz0 hP hN hY b.1 i

lemma lifted_product_eq_scanFactorProd {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) (p : Fin q → ℝ)
    (z : CrossIdx m → ℝ) (b : LiftedBranch m q) :
    (∏ j : Fin d, liftedFactor coordEquiv lev A p z b j) =
      (∏ i : Fin q, liftedRho (b.2 i) (p i)) *
        scanFactorProd (scanNormFactorVal lev A z b.1) := by
  rw [scanFactorProd]
  calc
    (∏ j : Fin d, liftedFactor coordEquiv lev A p z b j)
        = ∏ s : Fin q ⊕ Fin (m + 1),
            liftedFactor coordEquiv lev A p z b (coordEquiv.symm s) := by
          exact (Equiv.prod_comp coordEquiv.symm
            (fun j : Fin d => liftedFactor coordEquiv lev A p z b j)).symm
    _ = (∏ i : Fin q, liftedRho (b.2 i) (p i)) *
          (∏ i : Fin (m + 1), scanNormFactorVal lev A z b.1 i) := by
          rw [Fintype.prod_sum_type]
          simp [liftedFactor, activeFactor]

noncomputable def liftedBranchSum {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) (p : Fin q → ℝ)
    (z : CrossIdx m → ℝ) : ℝ :=
  ∑ b : LiftedBranch m q,
    scanSign A b.1 * ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j

lemma liftedBranchSum_eq_crossDetailValue {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (p : Fin q → ℝ) (a : Fin (m + 1) → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    liftedBranchSum coordEquiv lev A p
        ((fullScan lev e A).evalVec (crossInitState a)) =
      crossDetailValue lev e A a := by
  classical
  let z := (fullScan lev e A).evalVec (crossInitState a)
  unfold liftedBranchSum crossDetailValue scanReadoutVal
  rw [Fintype.sum_prod_type]
  calc
    (∑ g : Branch m, ∑ ε : Parity q,
        scanSign A g * ∏ j : Fin d,
          liftedFactor coordEquiv lev A p z (g, ε) j)
        = ∑ g : Branch m, ∑ ε : Parity q,
            (scanSign A g * scanFactorProd (scanNormFactorVal lev A z g)) *
              (∏ i : Fin q, liftedRho (ε i) (p i)) := by
          refine Finset.sum_congr rfl ?_
          intro g _
          refine Finset.sum_congr rfl ?_
          intro ε _
          rw [lifted_product_eq_scanFactorProd]
          ring
    _ = ∑ g : Branch m,
          (scanSign A g * scanFactorProd (scanNormFactorVal lev A z g)) *
            (∑ ε : Parity q, ∏ i : Fin q, liftedRho (ε i) (p i)) := by
          refine Finset.sum_congr rfl ?_
          intro g _
          rw [Finset.mul_sum]
    _ = (∑ g : Branch m,
          scanSign A g * scanFactorProd (scanNormFactorVal lev A z g)) *
            (∑ ε : Parity q, ∏ i : Fin q, liftedRho (ε i) (p i)) := by
          rw [Finset.sum_mul]
    _ = ∑ g : Branch m,
          scanSign A g * scanFactorProd (scanNormFactorVal lev A z g) := by
          rw [sum_parity_prod_liftedRho p hp0 hp1, mul_one]

noncomputable def liftedPinnedBranchSum {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) (p : Fin q → ℝ)
    (z : CrossIdx m → ℝ) (eps : Parity q) : ℝ :=
  ∑ b : LiftedBranch m q,
    (if b.2 = eps then scanSign A b.1 else 0) *
      ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j

lemma liftedPinnedBranchSum_eq_crossDetailValue_mul {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (p : Fin q → ℝ) (a : Fin (m + 1) → ℝ) (eps : Parity q)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    liftedPinnedBranchSum coordEquiv lev A p
        ((fullScan lev e A).evalVec (crossInitState a)) eps =
      crossDetailValue lev e A a * ∏ i : Fin q, liftedRho (eps i) (p i) := by
  classical
  let z := (fullScan lev e A).evalVec (crossInitState a)
  let rhoProd := ∏ i : Fin q, liftedRho (eps i) (p i)
  have hinner : ∀ g : Branch m,
      (∑ eps' : Parity q,
        (if eps' = eps then scanSign A g else 0) *
          ∏ j : Fin d, liftedFactor coordEquiv lev A p z (g, eps') j) =
      scanSign A g * ((∏ i : Fin q, liftedRho (eps i) (p i)) *
        scanFactorProd (scanNormFactorVal lev A z g)) := by
    intro g
    rw [Finset.sum_eq_single eps]
    · rw [lifted_product_eq_scanFactorProd]
      simp
    · intro eps' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ eps))
  have hbase : (∑ g : Branch m,
      scanSign A g * scanFactorProd (scanNormFactorVal lev A z g)) =
      scanReadoutVal lev A z := by
    unfold scanReadoutVal
    refine Finset.sum_congr rfl ?_
    intro g _
    rcases g with η | η <;> simp [scanSign]
  calc
    liftedPinnedBranchSum coordEquiv lev A p z eps
        = ∑ g : Branch m, ∑ eps' : Parity q,
            (if eps' = eps then scanSign A g else 0) *
              ∏ j : Fin d, liftedFactor coordEquiv lev A p z (g, eps') j := by
          unfold liftedPinnedBranchSum
          rw [Fintype.sum_prod_type]
    _ = ∑ g : Branch m, scanSign A g *
          (rhoProd * scanFactorProd (scanNormFactorVal lev A z g)) := by
          refine Finset.sum_congr rfl ?_
          intro g _
          exact hinner g
    _ = rhoProd * ∑ g : Branch m,
          scanSign A g * scanFactorProd (scanNormFactorVal lev A z g) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro g _
          ring
    _ = rhoProd * scanReadoutVal lev A z := by rw [hbase]
    _ = crossDetailValue lev e A a * rhoProd := by
          unfold crossDetailValue
          rw [mul_comm]

lemma liftedDetailNet_eval_error {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) (B : ℕ) (hd : 2 ≤ d)
    (hB : 1 ≤ B) {x : Fin d → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (he : ∀ a a0, |e a a0| ≤ A) :
    |Net.evalVec (liftedDetailNet coordEquiv lev e A B hd) x 0 -
        crossDetailValue lev e A
          (fun i => x (coordEquiv.symm (Sum.inr i)))| ≤
      (2 : ℝ) ^ d * A *
        (6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)) := by
  classical
  let p : Fin q → ℝ := fun i => x (coordEquiv.symm (Sum.inl i))
  let a : Fin (m + 1) → ℝ := fun i => x (coordEquiv.symm (Sum.inr i))
  let z := (fullScan lev e A).evalVec (crossInitState a)
  let err : ℝ := 6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)
  have hp0 : ∀ i, 0 ≤ p i := fun i => hx0 _
  have hp1 : ∀ i, p i ≤ 1 := fun i => hx1 _
  have ha0 : ∀ i, 0 ≤ a i := fun i => hx0 _
  have hprod_bound : ∀ b : LiftedBranch m q,
      |ActNet.evalVec (prodNet d B hd)
          (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
        ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j| ≤ err := by
    intro b
    apply prodNet_error d B hd hB
    intro j
    exact liftedFactor_bounds coordEquiv lev e hA p a hp0 hp1 ha0 he b j
  have hsum_diff :
      Net.evalVec (liftedDetailNet coordEquiv lev e A B hd) x 0 -
          liftedBranchSum coordEquiv lev A p z =
        ∑ b : LiftedBranch m q, scanSign A b.1 *
          (ActNet.evalVec (prodNet d B hd)
              (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
            ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j) := by
    rw [liftedDetailNet_eval coordEquiv lev e hA B hd hx0 hx1 he]
    unfold liftedBranchSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  have hcard : Fintype.card (LiftedBranch m q) = 2 ^ d := by
    have hd_eq : q + (m + 1) = d := by
      have hc := Fintype.card_congr coordEquiv
      simpa using hc.symm
    rw [card_liftedBranch, ← hd_eq]
    ring
  rw [← liftedBranchSum_eq_crossDetailValue coordEquiv lev e A p a hp0 hp1]
  rw [hsum_diff]
  calc
    |∑ b : LiftedBranch m q, scanSign A b.1 *
        (ActNet.evalVec (prodNet d B hd)
            (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
          ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j)|
        ≤ ∑ b : LiftedBranch m q,
            |scanSign A b.1 *
              (ActNet.evalVec (prodNet d B hd)
                  (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
                ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : LiftedBranch m q, A * err := by
          refine Finset.sum_le_sum ?_
          intro b _
          rw [abs_mul]
          have hsign : |scanSign A b.1| = A := by
            rcases b.1 with η | η <;> simp [scanSign, abs_of_pos hA]
          rw [hsign]
          exact mul_le_mul_of_nonneg_left (hprod_bound b) hA.le
    _ = (Fintype.card (LiftedBranch m q) : ℝ) * (A * err) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ d * A * err := by
          rw [hcard]
          norm_num
          ring

lemma liftedPinnedDetailNet_eval_error {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) (B : ℕ) (hd : 2 ≤ d)
    (hB : 1 ≤ B) (eps : Parity q)
    {x : Fin d → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (he : ∀ a a0, |e a a0| ≤ A) :
    |Net.evalVec (liftedPinnedDetailNet coordEquiv lev e A B hd eps) x 0 -
        crossDetailValue lev e A
          (fun i => x (coordEquiv.symm (Sum.inr i))) *
        (∏ i : Fin q, liftedRho (eps i) (x (coordEquiv.symm (Sum.inl i))))| ≤
      (2 : ℝ) ^ d * A *
        (6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)) := by
  classical
  let p : Fin q → ℝ := fun i => x (coordEquiv.symm (Sum.inl i))
  let a : Fin (m + 1) → ℝ := fun i => x (coordEquiv.symm (Sum.inr i))
  let z := (fullScan lev e A).evalVec (crossInitState a)
  let err : ℝ := 6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)
  have hp0 : ∀ i, 0 ≤ p i := fun i => hx0 _
  have hp1 : ∀ i, p i ≤ 1 := fun i => hx1 _
  have ha0 : ∀ i, 0 ≤ a i := fun i => hx0 _
  have hprod_bound : ∀ b : LiftedBranch m q,
      |ActNet.evalVec (prodNet d B hd)
          (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
        ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j| ≤ err := by
    intro b
    apply prodNet_error d B hd hB
    intro j
    exact liftedFactor_bounds coordEquiv lev e hA p a hp0 hp1 ha0 he b j
  have hsum_diff :
      Net.evalVec (liftedPinnedDetailNet coordEquiv lev e A B hd eps) x 0 -
          liftedPinnedBranchSum coordEquiv lev A p z eps =
        ∑ b : LiftedBranch m q,
          (if b.2 = eps then scanSign A b.1 else 0) *
            (ActNet.evalVec (prodNet d B hd)
                (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
              ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j) := by
    rw [liftedPinnedDetailNet_eval coordEquiv lev e hA B hd eps hx0 hx1 he]
    unfold liftedPinnedBranchSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  have hcard : Fintype.card (LiftedBranch m q) = 2 ^ d := by
    have hd_eq : q + (m + 1) = d := by
      have hc := Fintype.card_congr coordEquiv
      simpa using hc.symm
    rw [card_liftedBranch, ← hd_eq]
    ring
  rw [← liftedPinnedBranchSum_eq_crossDetailValue_mul coordEquiv lev e A p a eps hp0 hp1]
  rw [hsum_diff]
  calc
    |∑ b : LiftedBranch m q,
        (if b.2 = eps then scanSign A b.1 else 0) *
          (ActNet.evalVec (prodNet d B hd)
              (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
            ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j)|
        ≤ ∑ b : LiftedBranch m q,
            |(if b.2 = eps then scanSign A b.1 else 0) *
              (ActNet.evalVec (prodNet d B hd)
                  (fun j : Fin d => liftedFactor coordEquiv lev A p z b j) 0 -
                ∏ j : Fin d, liftedFactor coordEquiv lev A p z b j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : LiftedBranch m q, A * err := by
          refine Finset.sum_le_sum ?_
          intro b _
          rw [abs_mul]
          have hwt : |(if b.2 = eps then scanSign A b.1 else 0)| ≤ A := by
            split_ifs with hb
            · rcases b.1 with η | η <;> simp [scanSign, abs_of_pos hA]
            · simp [hA.le]
          exact mul_le_mul hwt (hprod_bound b) (abs_nonneg _) hA.le
    _ = (Fintype.card (LiftedBranch m q) : ℝ) * (A * err) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ d * A * err := by
          rw [hcard]
          norm_num
          ring

end Scan

end LipschitzNN
