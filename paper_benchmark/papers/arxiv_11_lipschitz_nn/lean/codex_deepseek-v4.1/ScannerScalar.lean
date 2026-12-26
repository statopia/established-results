import ScannerProduct
import ParallelAct

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Net

lemma input_le_width {n m : ℕ} (net : Net n m) : n ≤ net.width := by
  cases net with
  | affine L => exact le_max_left _ _
  | relu L rest => exact le_max_left _ _

/-- Append an affine-plus-ReLU layer after a network. -/
noncomputable def appendLayer {n m p : ℕ} (net : Net n m) (A : Layer p m) : Net n p :=
  match net with
  | .affine L => .relu (A.comp L) (.affine (Layer.id p))
  | .relu L rest => .relu L (appendLayer rest A)

@[simp] lemma evalVec_appendLayer {n m p : ℕ} (net : Net n m) (A : Layer p m)
    (x : Fin n → ℝ) :
    evalVec (appendLayer net A) x = reluVec (A.apply (evalVec net x)) := by
  induction net with
  | affine L =>
      simp only [appendLayer, evalVec, Layer.apply_comp, Layer.apply_id]
  | relu L rest ih =>
      simp only [appendLayer, evalVec, ih]

@[simp] lemma depth_appendLayer {n m p : ℕ} (net : Net n m) (A : Layer p m) :
    (appendLayer net A).depth = net.depth + 1 := by
  induction net with
  | affine L => simp [appendLayer, depth]
  | relu L rest ih => simp [appendLayer, depth, ih]

lemma width_appendLayer_le {n m p : ℕ} (net : Net n m) (A : Layer p m) :
    (appendLayer net A).width ≤ max n (net.width + p) := by
  induction net with
  | affine L =>
      simp only [appendLayer, width]
      omega
  | relu L rest ih =>
      simp only [appendLayer, width]
      have hrest_le := input_le_width rest
      have hih := ih A
      refine max_le (le_max_left _ _) ?_
      omega

end Net

namespace Scan

noncomputable def scanSign {m : ℕ} (A : ℝ) : Branch m → ℝ
  | Sum.inl _ => A
  | Sum.inr _ => -A

/-- Scalar ReLU network evaluating the normalized bivariate scanner and its signed branch
readout.  This version assumes `m + 1 ≥ 2`, so the balanced product networks apply. -/
noncomputable def crossDetailNet {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ)
    (hk : 2 ≤ m + 1) : Net (m + 1) 1 := by
  classical
  let eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m)) :=
    Fintype.equivFin (CrossIdx m)
  let q := Fintype.card (Branch m)
  let initFin : Layer (Fintype.card (CrossIdx m)) (m + 1) :=
    (crossInitLayer m).toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
  let scanCore : Net (Fintype.card (CrossIdx m)) (Fintype.card (CrossIdx m)) :=
    (fullScan lev e A).toNetAtWith eIdx
  let normFin : Layer (q * (m + 1)) (Fintype.card (CrossIdx m)) :=
    scanNormLayer lev eIdx A
  let normNet := Net.appendLayer scanCore normFin
  let prodNet0 : Net (q * (m + 1)) (q * 1) :=
    (ActNet.par q (prodNet (m + 1) B hk)).toNet
  let withProd := Net.comp normNet prodNet0
  let readFin : Layer 1 (q * 1) :=
    scanReadoutLayer (m := m) A
  let final := Net.comp withProd (Net.affine readFin)
  exact Net.relu initFin final

lemma crossDetailNet_eval_of_ge_two {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) {B : ℕ}
    (hk : 2 ≤ m + 1) {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (he : ∀ a a0, |e a a0| ≤ A) :
    Net.evalVec (crossDetailNet lev e A B hk) x 0 =
      ∑ g : Branch m,
        (match g with | Sum.inl _ => A | Sum.inr _ => -A) *
          ActNet.evalVec (prodNet (m + 1) B hk)
            (scanNormFactorVal lev A ((fullScan lev e A).evalVec (crossInitState x)) g) 0 := by
  classical
  let eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m)) :=
    Fintype.equivFin (CrossIdx m)
  let q := Fintype.card (Branch m)
  let z := (fullScan lev e A).evalVec (crossInitState x)
  have hz_nonneg : ∀ u, 0 ≤ z u :=
    fullScan_eval lev e he hA.le x hx |>.1
  have hx0 : ∀ i, 0 ≤ (crossInitState x) i := crossInitState_nonneg hx
  have hP : ∀ η, z (idxP η) ≤ A := fun η => fullScan_P_le lev e he hA.le x hx η
  have hN : ∀ η, z (idxN η) ≤ A := fun η => fullScan_N_le lev e he hA.le x hx η
  have hY : ∀ (q' : Fin m) γ, z (idxY q' γ) ≤ geomB lev q' := by
    intro q' γ
    simpa [geomB] using fullScan_Y_le lev e he hA.le x hx q' γ
  have hfac_nonneg : ∀ g (j : Fin (m + 1)), 0 ≤ scanNormFactorVal lev A z g j :=
    fun g j => scanNormFactorVal_nonneg lev hA hz_nonneg g j
  let eb : Branch m ≃ Fin (Fintype.card (Branch m)) := Fintype.equivFin (Branch m)
  let factors : Fin (Fintype.card (Branch m)) → Fin (m + 1) → ℝ :=
    fun g => scanNormFactorVal lev A z (eb.symm g)
  let initFin : Layer (Fintype.card (CrossIdx m)) (m + 1) :=
    (crossInitLayer m).toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
  let scanCore : Net (Fintype.card (CrossIdx m)) (Fintype.card (CrossIdx m)) :=
    (fullScan lev e A).toNetAtWith eIdx
  let normFin : Layer (q * (m + 1)) (Fintype.card (CrossIdx m)) :=
    scanNormLayer lev eIdx A
  let normNet := Net.appendLayer scanCore normFin
  let prodNet0 : Net (q * (m + 1)) (q * 1) :=
    (ActNet.par q (prodNet (m + 1) B hk)).toNet
  let withProd := Net.comp normNet prodNet0
  let readFin : Layer 1 (q * 1) := scanReadoutLayer (m := m) A
  have hinit : reluVec (initFin.apply x) = reindexVec eIdx (crossInitState x) := by
    dsimp [initFin]
    rw [ILayer.reindex_apply, crossInitLayer_apply]
    funext i
    simp only [reindexVec, unindexVec, reluVec]
    exact max_eq_left (hx0 (eIdx.symm i))
  have hscan : Net.evalVec scanCore
      (reindexVec eIdx (crossInitState x)) = reindexVec eIdx z := by
    dsimp [scanCore]
    rw [SigBlock.evalVec_toNetAtWith]
  have hnorm : reluVec (normFin.apply (reindexVec eIdx z)) = blockJoin factors := by
    dsimp [normFin]
    rw [scanNormLayer_apply]
    funext i
    simp only [reluVec, blockJoin]
    have hnonneg : 0 ≤ factors (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
      hfac_nonneg (eb.symm (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
    exact max_eq_left hnonneg
  have hprodEval : Net.evalVec prodNet0 (blockJoin factors) =
      blockJoin (fun g : Fin (Fintype.card (Branch m)) =>
        ActNet.evalVec (prodNet (m + 1) B hk) (factors g)) := by
    dsimp [prodNet0]
    rw [show (ActNet.par q (prodNet (m + 1) B hk)).toNet =
        ActNet.toNet (ActNet.par q (prodNet (m + 1) B hk)) by rfl]
    rw [ActNet.evalVec_toNet]
    exact ActNet.evalVec_par (prodNet (m + 1) B hk) factors
  have hnormNet : Net.evalVec normNet (reindexVec eIdx (crossInitState x)) =
      blockJoin factors := by
    dsimp [normNet]
    rw [Net.evalVec_appendLayer]
    change reluVec (normFin.apply (Net.evalVec scanCore
      (reindexVec eIdx (crossInitState x)))) = blockJoin factors
    rw [hscan, hnorm]
  have hwith : Net.evalVec withProd (reindexVec eIdx (crossInitState x)) =
      blockJoin (fun g : Fin (Fintype.card (Branch m)) =>
        ActNet.evalVec (prodNet (m + 1) B hk) (factors g)) := by
    dsimp [withProd]
    rw [Net.evalVec_comp]
    change Net.evalVec prodNet0 (Net.evalVec normNet
      (reindexVec eIdx (crossInitState x))) = _
    rw [hnormNet, hprodEval]
  change Net.evalVec (Net.relu initFin
    (Net.comp (Net.comp normNet prodNet0) (Net.affine readFin))) x 0 = _
  change Net.evalVec (Net.comp (Net.comp normNet prodNet0) (Net.affine readFin))
    (reluVec (initFin.apply x)) 0 = _
  rw [hinit, Net.evalVec_comp, Net.evalVec_comp]
  change readFin.apply (Net.evalVec prodNet0 (Net.evalVec normNet
    (reindexVec eIdx (crossInitState x)))) 0 = _
  rw [hnormNet, hprodEval]
  change (scanReadoutLayer (m := m) A).apply
    (blockJoin (fun g : Fin (Fintype.card (Branch m)) =>
      ActNet.evalVec (prodNet (m + 1) B hk) (factors g))) 0 = _
  rw [scanReadoutLayer_apply]
  simp only [blockJoin_apply]
  apply Finset.sum_congr rfl
  intro g _
  congr 2
  simp [factors, eb, z]

lemma crossDetailNet_eval_error {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B)
    (hk : 2 ≤ m + 1) {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (he : ∀ a a0, |e a a0| ≤ A) :
    |Net.evalVec (crossDetailNet lev e A B hk) x 0 -
        crossDetailValue lev e A x| ≤
      (Fintype.card (Branch m) : ℝ) * A *
        (6 * ((2 : ℝ) ^ Nat.clog 2 (m + 1) - 1) * (1 / 2 : ℝ) ^ (2 * B)) := by
  classical
  let z := (fullScan lev e A).evalVec (crossInitState x)
  have hz_nonneg : ∀ u, 0 ≤ z u :=
    fullScan_eval lev e he hA.le x hx |>.1
  have hP : ∀ η, z (idxP η) ≤ A := fun η => fullScan_P_le lev e he hA.le x hx η
  have hN : ∀ η, z (idxN η) ≤ A := fun η => fullScan_N_le lev e he hA.le x hx η
  have hY : ∀ (q' : Fin m) γ, z (idxY q' γ) ≤ geomB lev q' := by
    intro q' γ
    simpa [geomB] using fullScan_Y_le lev e he hA.le x hx q' γ
  let err : ℝ := 6 * ((2 : ℝ) ^ Nat.clog 2 (m + 1) - 1) *
    (1 / 2 : ℝ) ^ (2 * B)
  have herr0 : 0 ≤ err := by
    dsimp [err]
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (m + 1) := by
      exact_mod_cast Nat.one_le_pow (Nat.clog 2 (m + 1)) 2 (by norm_num)
    have hpow0 : 0 ≤ (2 : ℝ) ^ Nat.clog 2 (m + 1) - 1 := by linarith
    have hfrac : 0 ≤ (1 / 2 : ℝ) ^ (2 * B) := by positivity
    positivity
  have hbranch : ∀ g : Branch m,
      |ActNet.evalVec (prodNet (m + 1) B hk)
          (scanNormFactorVal lev A z g) 0 -
        scanFactorProd (scanNormFactorVal lev A z g)| ≤ err := by
    intro g
    apply prodNet_error (m + 1) B hk hB
    intro j
    exact ⟨scanNormFactorVal_nonneg lev hA hz_nonneg g j,
      scanNormFactorVal_le_one lev hA hz_nonneg hP hN hY g j⟩
  have hsum :
    |(∑ g : Branch m, scanSign A g *
          ActNet.evalVec (prodNet (m + 1) B hk)
            (scanNormFactorVal lev A z g) 0) -
      (∑ g : Branch m, scanSign A g *
          scanFactorProd (scanNormFactorVal lev A z g))| ≤
      (Fintype.card (Branch m) : ℝ) * A * err := by
    have hrewrite : (∑ g : Branch m, scanSign A g *
          ActNet.evalVec (prodNet (m + 1) B hk)
            (scanNormFactorVal lev A z g) 0) -
        (∑ g : Branch m, scanSign A g *
          scanFactorProd (scanNormFactorVal lev A z g)) =
        ∑ g : Branch m, scanSign A g *
          (ActNet.evalVec (prodNet (m + 1) B hk)
            (scanNormFactorVal lev A z g) 0 -
          scanFactorProd (scanNormFactorVal lev A z g)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro g _
      ring
    rw [hrewrite]
    have h1 : |∑ g : Branch m,
        scanSign A g *
          (ActNet.evalVec (prodNet (m + 1) B hk)
            (scanNormFactorVal lev A z g) 0 -
          scanFactorProd (scanNormFactorVal lev A z g))| ≤
        ∑ g : Branch m,
          |scanSign A g *
            (ActNet.evalVec (prodNet (m + 1) B hk)
              (scanNormFactorVal lev A z g) 0 -
            scanFactorProd (scanNormFactorVal lev A z g))| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun g : Branch m =>
          scanSign A g *
            (ActNet.evalVec (prodNet (m + 1) B hk)
              (scanNormFactorVal lev A z g) 0 -
            scanFactorProd (scanNormFactorVal lev A z g))) Finset.univ
    have h2 : (∑ g : Branch m,
          |scanSign A g *
            (ActNet.evalVec (prodNet (m + 1) B hk)
              (scanNormFactorVal lev A z g) 0 -
            scanFactorProd (scanNormFactorVal lev A z g))|) ≤
        ∑ _g : Branch m, A * err := by
      refine Finset.sum_le_sum ?_
      intro g _
      rw [abs_mul]
      have hsign : |scanSign A g| = A := by
        cases g <;> simp [scanSign, abs_of_pos hA]
      rw [hsign]
      exact mul_le_mul_of_nonneg_left (hbranch g) hA.le
    refine h1.trans (h2.trans ?_)
    have heq : (∑ _g : Branch m, A * err) =
        (Fintype.card (Branch m) : ℝ) * A * err := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    exact le_of_eq heq
  have heval := crossDetailNet_eval_of_ge_two (B := B) lev e hA hk hx he
  rw [heval]
  change |(∑ g : Branch m, scanSign A g *
      ActNet.evalVec (prodNet (m + 1) B hk)
        (scanNormFactorVal lev A z g) 0) - scanReadoutVal lev A z| ≤ _
  unfold scanReadoutVal
  exact hsum

end Scan

end LipschitzNN
