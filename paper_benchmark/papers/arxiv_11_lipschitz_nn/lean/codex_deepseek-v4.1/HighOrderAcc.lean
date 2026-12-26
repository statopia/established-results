import HighOrderNet
import NetTools

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Nonzero-layer certificate for the local high-order product block -/

lemma binLayerFirst_hasNonzero :
    binLayerFirst.HasNonzeroEntry := by
  refine ⟨binTripleIndex 0 0, 0, ?_⟩
  simp [binLayerFirst, binIdxLocal_tripleIndex, binIdxGroup_tripleIndex, sqLayer1, binA]

lemma binRefineLayer_hasNonzero (i : ℕ) :
    (binRefineLayer i).HasNonzeroEntry := by
  refine ⟨binTripleIndex 0 2, binTripleIndex 0 2, ?_⟩
  simp [binRefineLayer, binIdxGroup_tripleIndex, binIdxLocal_tripleIndex, sqRefineLayer]

lemma binOutLayer_hasNonzero (D : ℕ) :
    (binOutLayer D).HasNonzeroEntry := by
  refine ⟨0, binTripleIndex 0 2, ?_⟩
  simp [binOutLayer, binIdxGroup_tripleIndex, binIdxLocal_tripleIndex, binCoeff, sqOutLayer]

lemma binActFrom_hasNonzero : ∀ k : ℕ, (binActFrom k).AllLayersNonzero
  | 0 => ActNet.allLayersNonzero_start binLayerFirst binLayerFirst_hasNonzero
  | k + 1 => by
      change (ActNet.append (binActFrom k) (binRefineLayer (k + 1))).AllLayersNonzero
      exact ActNet.allLayersNonzero_append _ _ (binActFrom_hasNonzero k)
        (binRefineLayer_hasNonzero (k + 1))

lemma binAct_hasNonzero (D : ℕ) :
    (binAct D).AllLayersNonzero := by
  cases D with
  | zero => exact ActNet.allLayersNonzero_start binLayerFirst binLayerFirst_hasNonzero
  | succ k => exact binActFrom_hasNonzero k

lemma binActFull_hasNonzero (B : ℕ) :
    (binActFull B).AllLayersNonzero := by
  unfold binActFull
  exact ActNet.allLayersNonzero_append _ _ (binAct_hasNonzero B) (binOutLayer_hasNonzero B)

lemma projScalarLayer_hasNonzero (n : ℕ) (hn : 0 < n) :
    (projScalarLayer n).HasNonzeroEntry := by
  refine ⟨⟨0, hn⟩, finProdFinEquiv (⟨0, hn⟩, (0 : Fin 1)), ?_⟩
  simp [projScalarLayer]

lemma productStage_hasNonzero (n B : ℕ) (hn : 0 < n) :
    (productStage n B).AllLayersNonzero := by
  unfold productStage
  have hpar := ActNet.allLayersNonzero_par (n := n) (binActFull B) hn
    (binActFull_hasNonzero B)
  exact ActNet.allLayersNonzero_append _ _ hpar (projScalarLayer_hasNonzero n hn)

lemma prodCore_hasNonzero (B : ℕ) (m : ℕ) :
    (prodCore B m).AllLayersNonzero := by
  induction m with
  | zero => simp [prodCore, ActNet.AllLayersNonzero]
  | succ m ih =>
      rw [prodCore]
      exact ActNet.allLayersNonzero_comp _ _ (productStage_hasNonzero (2 ^ m) B (by positivity)) ih

lemma highL1_hasNonzero (d K : ℕ) (hK : 0 < K) (hd : 0 < d) (τ : GridNode d K) :
    (highL1 d K τ).HasNonzeroEntry := by
  let i : Fin d := ⟨0, hd⟩
  refine ⟨finProdFinEquiv (i, (0 : Fin 4)), i, ?_⟩
  rw [highL1]
  simp only [Matrix.of_apply]
  rw [finProdFinEquiv_symm_pair]
  simp [i, hK.ne']

lemma highL2_hasNonzero (d : ℕ) (hd : 0 < d) :
    (highL2 d).HasNonzeroEntry := by
  let i : Fin d := ⟨0, hd⟩
  refine ⟨finProdFinEquiv (i, (0 : Fin 3)), finProdFinEquiv (i, (0 : Fin 4)), ?_⟩
  rw [highL2]
  simp only [Matrix.of_apply]
  rw [finProdFinEquiv_symm_pair, finProdFinEquiv_symm_pair]
  simp [i]

lemma highFeat_hasNonzero (d K : ℕ) (hK : 0 < K) (hd : 0 < d) (τ : GridNode d K) :
    (highFeat d K τ).AllLayersNonzero := by
  unfold highFeat
  exact ActNet.allLayersNonzero_comp _ _
    (ActNet.allLayersNonzero_start (highL1 d K τ) (highL1_hasNonzero d K hK hd τ))
    (ActNet.allLayersNonzero_start (highL2 d) (highL2_hasNonzero d hd))

lemma highBranchLayer_hasNonzero (d u K : ℕ) (hK : 0 < K) (hd : 0 < d)
    (α : MultiIndex d) (τ : GridNode d K) :
    (highBranchLayer d u K α τ).HasNonzeroEntry := by
  let i0 : Fin d := ⟨0, hd⟩
  let g0 : Fin (highBranchCount α) := ⟨0, highBranchCount_pos α⟩
  let q0 : Fin (highPadPower (d + u)) :=
    ⟨0, lt_of_lt_of_le (by omega : 0 < d) (highPadPower_ge_d d u)⟩
  refine ⟨finProdFinEquiv (g0, q0), finProdFinEquiv (i0, (0 : Fin 3)), ?_⟩
  rw [highBranchLayer]
  simp only [Matrix.of_apply]
  rw [finProdFinEquiv_symm_pair]
  have hf : highFactorFeature d u α g0 q0 =
      some (finProdFinEquiv (i0, (0 : Fin 3))) := by
    simpa [q0, i0] using
      highFactorFeature_lt_d (d := d) (u := u) α g0 q0 (by simpa [q0] using hd)
  rw [hf]
  simp

lemma highReadoutLayer_hasNonzero (d K : ℕ) (hK : 0 < K) (α : MultiIndex d) :
    (highReadoutLayer d K α).HasNonzeroEntry := by
  let g0 : Fin (highBranchCount α) := ⟨0, highBranchCount_pos α⟩
  refine ⟨0, g0, ?_⟩
  simp only [highReadoutLayer, Matrix.of_apply]
  have hsign : highSign α g0 ≠ 0 := by
    have h := highSign_abs α g0
    have hpos : (0 : ℝ) < |highSign α g0| := by rw [h]; norm_num
    exact abs_pos.mp hpos
  have hinv : ((K : ℝ)⁻¹) ^ multiOrder α ≠ 0 := by
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
    exact pow_ne_zero _ (inv_ne_zero hKne)
  exact mul_ne_zero hsign hinv

lemma highLocalAct_hasNonzero (d u K : ℕ) (hK : 0 < K) (hd : 0 < d)
    (α : MultiIndex d) (τ : GridNode d K) (M : ℕ) :
    (highLocalAct d u K α τ M).AllLayersNonzero := by
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let q := highBranchCount α
  have hq : 0 < q := highBranchCount_pos α
  have hstep1 : (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ)).AllLayersNonzero :=
    ActNet.allLayersNonzero_append _ _
      (highFeat_hasNonzero d K hK hd τ)
      (highBranchLayer_hasNonzero d u K hK hd α τ)
  have hpar : (ActNet.par q (prodCore B m)).AllLayersNonzero :=
    ActNet.allLayersNonzero_par (prodCore B m) hq (prodCore_hasNonzero B m)
  have hstep2 : (ActNet.append (ActNet.par q (prodCore B m)) (projScalarLayer q)).AllLayersNonzero :=
    ActNet.allLayersNonzero_append _ _ hpar (projScalarLayer_hasNonzero q hq)
  unfold highLocalAct
  exact ActNet.allLayersNonzero_comp _ _ hstep1 hstep2

lemma highLocalBaseNet_hasNonzero (d u K : ℕ) (hK : 0 < K) (hd : 0 < d)
    (α : MultiIndex d) (τ : GridNode d K) (M : ℕ) :
    (highLocalBaseNet d u K α τ M).AllLayersNonzero := by
  unfold highLocalBaseNet
  exact ActNet.allLayersNonzero_finish _ _
    (highLocalAct_hasNonzero d u K hK hd α τ M)
    (highReadoutLayer_hasNonzero d K hK α)

lemma scaleFinal_hasNonzero {d : ℕ} (c : ℝ) (hc : c ≠ 0) :
    (net : Net d 1) → net.AllLayersNonzero →
      (Net.scaleFinal c net).AllLayersNonzero
  | Net.affine L, h => by
      unfold Net.scaleFinal Net.AllLayersNonzero
      obtain ⟨i, j, hij⟩ := h
      refine ⟨i, j, ?_⟩
      simp only [Net.scaleFinal, Layer.scaleOutput, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc hij
  | Net.relu L rest, h => by
      unfold Net.scaleFinal Net.AllLayersNonzero
      exact ⟨h.1, scaleFinal_hasNonzero c hc rest h.2⟩

end LipschitzNN
