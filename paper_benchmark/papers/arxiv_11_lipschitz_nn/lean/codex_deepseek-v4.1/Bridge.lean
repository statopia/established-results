import ScanCore
import CrossDetail
import PadNet
import FactorChain

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Numeric-to-indexed bridge for activation networks -/

namespace ActNet

noncomputable def toIAct : {n m : ℕ} → (net : ActNet n m) →
    IActNet (Fin n) inferInstance (Fin m) inferInstance
  | _, _, .id n => .id (Fin n) inferInstance
  | n, m, .relu (p := p) L rest =>
      .relu (α := Fin n) (μ := Fin p) (β := Fin m)
        inferInstance inferInstance inferInstance
        (⟨L.W, L.b⟩ : ILayer (Fin n) (Fin p)) (toIAct rest)

lemma evalVec_toIAct : {n m : ℕ} → (net : ActNet n m) → (x : Fin n → ℝ) →
    IActNet.evalVec net.toIAct x = ActNet.evalVec net x
  | _, _, .id _, _ => rfl
  | _, _, .relu L rest, x => by
      simp only [toIAct, IActNet.evalVec, ActNet.evalVec]
      rw [evalVec_toIAct rest]
      have h : irelu ((⟨L.W, L.b⟩ : ILayer _ _).apply x) = reluVec (L.apply x) := by
        ext i; rfl
      rw [h]

lemma depth_toIAct : {n m : ℕ} → (net : ActNet n m) → IActNet.depth net.toIAct = net.depth
  | _, _, .id _ => rfl
  | _, _, .relu L rest => by
      simp only [toIAct, IActNet.depth, ActNet.depth]
      exact congrArg Nat.succ (depth_toIAct rest)

lemma width_toIAct_le : {n m : ℕ} → (net : ActNet n m) →
    IActNet.width net.toIAct ≤ net.width
  | _, _, .id n => by simp [toIAct, IActNet.width, ActNet.width]
  | _, _, .relu (p := p) L rest => by
      simp only [toIAct, IActNet.width, ActNet.width, Fintype.card_fin]
      have h := width_toIAct_le rest
      exact max_le (le_max_left _ _) (h.trans (le_max_right _ _))

lemma iAdmissibleSets_toILayer {n p : ℕ} (L : Layer p n) :
    iAdmissibleSets (⟨L.W, L.b⟩ : ILayer (Fin n) (Fin p)) =
      admissibleSets L.W L.b := by
  classical
  ext S
  simp [iAdmissibleSets, admissibleSets, IAdmissible, Admissible, OppositeRow]

lemma iSubmatrixNorm_toILayer {n p : ℕ} (L : Layer p n)
    (S : Finset (Fin p)) (T : Finset (Fin n)) :
    iSubmatrixNorm (⟨L.W, L.b⟩ : ILayer (Fin n) (Fin p)) S T =
      submatrixNorm L.W S T := by
  classical
  rfl

lemma iLayerFactor_toILayer {n p : ℕ} (L : Layer p n)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    iLayerFactor (⟨L.W, L.b⟩ : ILayer (Fin n) (Fin p)) prev hprev =
      layerFactor L.W L.b prev hprev := by
  classical
  unfold iLayerFactor layerFactor
  simp only [iAdmissibleSets_toILayer, iSubmatrixNorm_toILayer]

lemma tailFamily_toIAct : {n m : ℕ} → (net : ActNet n m) →
    ∀ prev : Finset (Finset (Fin n)),
      IActNet.tailFamily net.toIAct prev = ActNet.tailPrev net prev
  | _, _, .id _, prev => rfl
  | _, _, .relu L rest, prev => by
      simp only [toIAct, IActNet.tailFamily, ActNet.tailPrev]
      rw [iAdmissibleSets_toILayer]
      exact tailFamily_toIAct rest (admissibleSets L.W L.b)

lemma iHiddenProd_toIAct : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    IActNet.iHiddenProd net.toIAct prev hprev = ActNet.hiddenProd net prev hprev
  | _, _, .id _, _, _ => rfl
  | _, _, .relu L rest, prev, hprev => by
      simp only [toIAct, IActNet.iHiddenProd, ActNet.hiddenProd]
      rw [iLayerFactor_toILayer]
      have hrec := iHiddenProd_toIAct rest
        (iAdmissibleSets (⟨L.W, L.b⟩ : ILayer (Fin _) (Fin _)))
        (iAdmissibleSets_nonempty _)
      have hcong := ActNet.hiddenProd_congr_prev rest
        (iAdmissibleSets (⟨L.W, L.b⟩ : ILayer (Fin _) (Fin _)))
        (admissibleSets L.W L.b) (iAdmissibleSets_nonempty _)
        (admissibleSets_nonempty L.W L.b) (iAdmissibleSets_toILayer L)
      rw [hrec, hcong]

lemma iFineBound_toIAct : {n m : ℕ} → {net : ActNet n m} →
    {prev : Finset (Finset (Fin n))} → {g : ℝ} →
    ActNet.FineBound net prev g → IActNet.IFineBound net.toIAct prev g
  | _, _, _, _, _, h => by
      induction h with
      | id n prev =>
          exact IActNet.IFineBound.id (Fin n) inferInstance prev
      | relu L rest prev g₁ g₂ hg₁ hg₂ hL hRest ih =>
          have hL' : IBoundOn (⟨L.W, L.b⟩ : ILayer (Fin _) (Fin _)) prev g₁ := by
            intro S T hS hT
            rw [iSubmatrixNorm_toILayer]
            exact hL S T (by simpa using hS) hT
          have hRest' : IActNet.IFineBound rest.toIAct
              (iAdmissibleSets (⟨L.W, L.b⟩ : ILayer (Fin _) (Fin _))) g₂ := by
            rw [iAdmissibleSets_toILayer]
            exact ih
          exact IActNet.IFineBound.relu
            (⟨L.W, L.b⟩ : ILayer (Fin _) (Fin _)) rest.toIAct prev g₁ g₂ hg₁ hg₂ hL' hRest'

end ActNet

/-! ## Arbitrary-length product networks -/

lemma reluVec_padLayer (k P : ℕ) (h : k ≤ P) (z : Fin k → ℝ) (hz : ∀ j, 0 ≤ z j) :
    reluVec ((padLayer k P h).apply z) = (padLayer k P h).apply z := by
  funext i
  rw [reluVec]
  rw [padLayer_apply]
  by_cases hi : i.val < k
  · rw [dif_pos hi]
    exact max_eq_left (hz (⟨i.val, hi⟩ : Fin k))
  · rw [dif_neg hi]
    norm_num

/-- Product of `k` factors in `[0,1]`, approximated by a balanced binary product network.
Requires `k ≥ 2`, so `m = Nat.clog 2 k ≥ 1`. -/
noncomputable def prodNet (k B : ℕ) (hk : 2 ≤ k) : ActNet k 1 :=
  let P := 2 ^ Nat.clog 2 k
  let hle : k ≤ P := Nat.le_pow_clog (by norm_num) k
  ActNet.relu (padLayer k P hle) (prodCore B (Nat.clog 2 k))

lemma evalVec_prodNet (k B : ℕ) (hk : 2 ≤ k) (z : Fin k → ℝ)
    (hz : ∀ j, 0 ≤ z j) :
    ActNet.evalVec (prodNet k B hk) z 0 =
      ActNet.evalVec (prodCore B (Nat.clog 2 k))
        (fun i : Fin (2 ^ Nat.clog 2 k) =>
          (padLayer k (2 ^ Nat.clog 2 k) (Nat.le_pow_clog (by norm_num) k)).apply z i) 0 := by
  simp only [prodNet, ActNet.evalVec]
  rw [reluVec_padLayer k (2 ^ Nat.clog 2 k) (Nat.le_pow_clog (by norm_num) k) z hz]

lemma depth_prodNet (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) :
    (prodNet k B hk).depth = Nat.clog 2 k * (B + 2) + 1 := by
  simp [prodNet, ActNet.depth, depth_prodCore hB]

lemma width_prodNet_le (k B : ℕ) (hk : 2 ≤ k) :
    (prodNet k B hk).width ≤ 10 * 2 ^ Nat.clog 2 k := by
  simp only [prodNet, ActNet.width]
  apply max_le
  · have hkP : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
    have hP : 0 < 2 ^ Nat.clog 2 k := pow_pos (by norm_num : 0 < 2) _
    nlinarith
  · exact width_prodCore_le B _

lemma width_prodNet_le_half_pow (k B : ℕ) (hk : 2 ≤ k) :
    (prodNet k B hk).width ≤ 5 * 2 ^ Nat.clog 2 k := by
  classical
  let m := Nat.clog 2 k
  have hm : 1 ≤ m := by
    unfold m
    by_contra h
    have hm0 : m = 0 := by omega
    have hk1 : k ≤ 2 ^ 0 := by simpa [m, hm0] using (Nat.le_pow_clog (by norm_num : 1 < 2) k)
    norm_num at hk1
    omega
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hclog : Nat.clog 2 k = m' + 1 := by
    change m = m' + 1
    exact hm'
  simp only [prodNet, ActNet.width]
  rw [hclog]
  apply max_le
  · have hkP : k ≤ 2 ^ (m' + 1) := by
      rw [← hclog]
      exact Nat.le_pow_clog (by norm_num : 1 < 2) k
    have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
    omega
  · calc
      (prodCore B (m' + 1)).width ≤ 10 * 2 ^ m' := width_prodCore_succ_le B m'
      _ = 5 * 2 ^ (m' + 1) := by rw [pow_succ]; ring

lemma width_prodNet_le_ten_mul (k B : ℕ) (hk : 2 ≤ k) :
    (prodNet k B hk).width ≤ 10 * k := by
  calc
    (prodNet k B hk).width ≤ 5 * 2 ^ Nat.clog 2 k := width_prodNet_le_half_pow k B hk
    _ ≤ 10 * k := by
      have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < k)
      have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
      have hpred : Nat.clog 2 k = (Nat.clog 2 k).pred + 1 :=
        (Nat.succ_pred_eq_of_pos hpos).symm
      have hpow : 2 ^ Nat.clog 2 k < 2 * k := by
        rw [hpred, pow_succ]
        nlinarith
      nlinarith

lemma padLayer_range (k P : ℕ) (h : k ≤ P) (z : Fin k → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (i : Fin P) :
    0 ≤ (padLayer k P h).apply z i ∧ (padLayer k P h).apply z i ≤ 1 := by
  rw [padLayer_apply]
  by_cases hi : i.val < k
  · rw [dif_pos hi]; exact hz _
  · rw [dif_neg hi]; constructor <;> norm_num

lemma prodNet_range (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) (z : Fin k → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    0 ≤ ActNet.evalVec (prodNet k B hk) z 0 ∧
      ActNet.evalVec (prodNet k B hk) z 0 ≤ 1 := by
  rw [evalVec_prodNet k B hk z (fun j => (hz j).1)]
  let P := 2 ^ Nat.clog 2 k
  let hle : k ≤ P := Nat.le_pow_clog (by norm_num) k
  have hpad : ∀ i : Fin P, 0 ≤ (padLayer k P hle).apply z i ∧
      (padLayer k P hle).apply z i ≤ 1 :=
    fun i => padLayer_range k P hle z hz i
  exact prodCore_mem_unit hB (Nat.clog 2 k) _ hpad

lemma prodLat_prod_pad (k P : ℕ) (h : k ≤ P) (z : Fin k → ℝ) :
    (∏ i : Fin P, (padLayer k P h).apply z i) = ∏ j : Fin k, z j := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin P => i.val < k)]
  have hlt : (∏ i ∈ Finset.univ.filter (fun i : Fin P => i.val < k),
      (padLayer k P h).apply z i) = ∏ j : Fin k, z j := by
    refine Finset.prod_bij
      (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i hi
      simp
    · intro i hi j hj heq
      exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
    · intro j _
      refine ⟨Fin.castLE h j, ?_, ?_⟩
      · simp [j.isLt]
      · exact Fin.ext rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [padLayer_apply, dif_pos hi]
  have hge : (∏ i ∈ Finset.univ.filter (fun i : Fin P => ¬ i.val < k),
      (padLayer k P h).apply z i) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [padLayer_apply, dif_neg hi]
  rw [hlt, hge, mul_one]

lemma prodNet_error (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) (z : Fin k → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    |ActNet.evalVec (prodNet k B hk) z 0 - ∏ j : Fin k, z j| ≤
      6 * ((2 : ℝ) ^ Nat.clog 2 k - 1) * (1 / 2 : ℝ) ^ (2 * B) := by
  rw [evalVec_prodNet k B hk z (fun j => (hz j).1)]
  let P := 2 ^ Nat.clog 2 k
  let hle : k ≤ P := Nat.le_pow_clog (by norm_num) k
  have hpad : ∀ i : Fin P, 0 ≤ (padLayer k P hle).apply z i ∧
      (padLayer k P hle).apply z i ≤ 1 :=
    fun i => padLayer_range k P hle z hz i
  have herr := prodCore_error hB (Nat.clog 2 k)
    (fun i : Fin P => (padLayer k P hle).apply z i) hpad
  rw [prodLat_prod_pad k P hle z] at herr
  exact herr

lemma prodNet_zero (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) (z : Fin k → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (j0 : Fin k) (hz0 : z j0 = 0) :
    ActNet.evalVec (prodNet k B hk) z 0 = 0 := by
  rw [evalVec_prodNet k B hk z (fun j => (hz j).1)]
  let P := 2 ^ Nat.clog 2 k
  let hle : k ≤ P := Nat.le_pow_clog (by norm_num) k
  have hpad : ∀ i : Fin P, 0 ≤ (padLayer k P hle).apply z i ∧
      (padLayer k P hle).apply z i ≤ 1 :=
    fun i => padLayer_range k P hle z hz i
  have hzpad : ∃ i : Fin P, (padLayer k P hle).apply z i = 0 := by
    refine ⟨⟨j0.val, lt_of_lt_of_le j0.isLt hle⟩, ?_⟩
    rw [padLayer_apply]
    rw [dif_pos j0.isLt]
    simpa using hz0
  exact prodCore_zero hB (Nat.clog 2 k) _ hpad hzpad

lemma fineBound_prodNet (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) :
    ActNet.FineBound (prodNet k B hk) {Finset.univ} (binFactor B ^ Nat.clog 2 k) := by
  classical
  let P := 2 ^ Nat.clog 2 k
  let hle : k ≤ P := Nat.le_pow_clog (by norm_num) k
  have hpad : Layer.BoundOn (padLayer k P hle).W (padLayer k P hle).b
      ({Finset.univ} : Finset (Finset (Fin k))) 1 :=
    padLayer_boundOn hle {Finset.univ}
  have hcore0 := fineBound_prodCore hB (Nat.clog 2 k)
  have hcore : ActNet.FineBound (prodCore B (Nat.clog 2 k))
      (admissibleSets (padLayer k P hle).W (padLayer k P hle).b)
      (binFactor B ^ Nat.clog 2 k) :=
    ActNet.fineBound_univ_to_all (prodCore B (Nat.clog 2 k))
      (admissibleSets (padLayer k P hle).W (padLayer k P hle).b) hcore0
  have hnonneg : 0 ≤ binFactor B ^ Nat.clog 2 k :=
    pow_nonneg (binFactor_nonneg B) _
  have hrel := ActNet.FineBound.relu (padLayer k P hle) (prodCore B (Nat.clog 2 k))
    ({Finset.univ} : Finset (Finset (Fin k))) 1
    (binFactor B ^ Nat.clog 2 k) (by norm_num) hnonneg hpad hcore
  simpa [prodNet, one_mul] using hrel

end LipschitzNN
