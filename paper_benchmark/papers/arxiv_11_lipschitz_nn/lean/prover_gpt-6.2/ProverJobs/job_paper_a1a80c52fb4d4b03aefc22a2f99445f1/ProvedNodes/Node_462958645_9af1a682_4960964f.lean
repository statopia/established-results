import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1172087451_9993143d_184c8452
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_3461414117_71993a05_eeb5df0d
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ExternalNodes.Node_e566030ae665477195c8
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ExternalNodes.Node_99cd093ae8574ecba635
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ExternalNodes.Node_8d96ba27abe848d7a076




open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem parity_array_scanner_9af1a682 : ∀ (r : ℕ) (hr : 2 ≤ r)
    (K : Fin r → ℕ) (hK : ∀ q : Fin r, 0 < K q) (E : ℝ) (hE : 0 < E),
    let first : Fin r := ⟨0, by omega⟩
    let outer (j : Fin (r - 1)) : Fin r := ⟨j.val + 1, by have hj := j.isLt; omega⟩
    let h (q : Fin r) : ℝ := 1 / (K q : ℝ)
    let Q : ℕ := ∏ q : Fin r, K q
    let Qo : ℕ := ∏ j : Fin (r - 1), K (outer j)
    let B (j : Fin (r - 1)) : ℝ := Real.rpow (h (outer j)) (3 / 2 : ℝ) / 2
    let R2 : ℝ := ∑ j : Fin (r - 1), E ^ (2 : ℕ) / h (outer j) ^ (2 : ℕ)
    let T (q : Fin r) (a : Fin (K q)) (t : ℝ) : ℝ :=
      (2 / h q) * max 0 (h q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h q|)
    let Parity := Fin (r - 1) → Fin 2
    let Outputs := (Parity × Fin 2) ⊕ (Fin (r - 1) × Fin 2)
    let outputIndex := Fintype.equivFin Outputs
    ∃ (n : ℕ) (g : Fin (n + 1) → ℝ),
      n ≤ 2 * (∑ j : Fin (r - 1), K (outer j)) + 4 * Qo + 4 * Q ∧
      (∀ k : Fin (n + 1), 0 ≤ g k) ∧
      (∏ k : Fin (n + 1), g k) ≤
        (∏ j : Fin (r - 1), Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2)) *
          (1 + R2) ^ Qo * (1 + 4 * E ^ (2 : ℕ) / h first ^ (2 : ℕ) + R2) ^ Q ∧
      ∀ (b : ((q : Fin r) → Fin (K q)) → ℝ),
        (∀ a : (q : Fin r) → Fin (K q), |b a| ≤ E) →
        ∃ net : VectorReLUNet r (Fintype.card Outputs) n,
          net.width ≤ 2 ^ r + 4 * r - 1 ∧
          (∀ k : Fin (n + 1), net.layerSSNP k ≤ g k) ∧
          ∀ x : UnitCube r,
            let z := net.eval (fun q : Fin r => (x q : ℝ))
            let P (tau : Parity) : ℝ := z (outputIndex (Sum.inl (tau, 0)))
            let N (tau : Parity) : ℝ := z (outputIndex (Sum.inl (tau, 1)))
            let Y (j : Fin (r - 1)) (gamma : Fin 2) : ℝ :=
              z (outputIndex (Sum.inr (j, gamma)))
            (∀ tau : Parity, P tau ∈ Set.Icc (0 : ℝ) E ∧ N tau ∈ Set.Icc (0 : ℝ) E) ∧
            (∀ (j : Fin (r - 1)) (gamma : Fin 2), Y j gamma ∈ Set.Icc (0 : ℝ) (B j)) ∧
            (∑ a : (q : Fin r) → Fin (K q), b a * ∏ q : Fin r, T q (a q) (x q : ℝ)) =
              ∑ tau : Parity, (P tau - N tau) * ∏ j : Fin (r - 1), (Y j (tau j) / B j) := by
  /- @proof-region region.target-node.session.7ed5e54b900c4a57 begin -/
  classical
  intro r hr K hK E hE first outer h Q Qo B R2 T Parity Outputs outputIndex
  have hp (q : Fin r) : 0 < h q := by
    change 0 < 1 / (K q : ℝ)
    have hk : 0 < (K q : ℝ) := by exact_mod_cast hK q
    positivity
  have hB (j : Fin (r - 1)) : 0 < B j := by
    change 0 < Real.rpow (h (outer j)) (3 / 2 : ℝ) / 2
    exact div_pos (Real.rpow_pos_of_pos (hp (outer j)) _) (by norm_num)
  have hR : 0 ≤ R2 := by
    change 0 ≤ ∑ j : Fin (r - 1), E ^ 2 / h (outer j) ^ 2
    positivity
  let profile (q : Fin r) (a : Fin (K q)) (t : ℝ) :=
    h q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h q|
  have hT (q : Fin r) (a : Fin (K q)) (t : ℝ) : T q a t ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ (2 / h q) * max 0 (profile q a t) ∧
      (2 / h q) * max 0 (profile q a t) ≤ 1
    have hd : 0 ≤ 2 / h q := by positivity
    have hm : max 0 (profile q a t) ≤ h q / 2 := by
      apply max_le
      · positivity
      · dsimp [profile]
        linarith [abs_nonneg (t - ((a.val : ℝ) + 1 / 2) * h q)]
    refine ⟨mul_nonneg hd (le_max_left _ _), ?_⟩
    calc
      _ ≤ (2 / h q) * (h q / 2) := mul_le_mul_of_nonneg_left hm hd
      _ = 1 := by field_simp [(hp q).ne']
  have hsupport (q : Fin r) (a : Fin (K q)) (t : ℝ) :
      0 < T q a t ↔ (a.val : ℝ) * h q < t ∧ t < ((a.val : ℝ) + 1) * h q := by
    have hh := hp q
    have hd : 0 < 2 / h q := by positivity
    change 0 < (2 / h q) * max 0 (profile q a t) ↔ _
    rw [mul_pos_iff_of_pos_left hd, lt_max_iff]
    simp only [lt_irrefl, false_or]
    change 0 < h q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h q| ↔ _
    rw [sub_pos, abs_lt]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hunique (q : Fin r) (a a' : Fin (K q)) (t : ℝ)
      (ha : 0 < T q a t) (ha' : 0 < T q a' t) : a = a' := by
    obtain ⟨hl, hu⟩ := (hsupport q a t).mp ha
    obtain ⟨hl', hu'⟩ := (hsupport q a' t).mp ha'
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hc : (a.val : ℝ) + 1 ≤ (a'.val : ℝ) := by exact_mod_cast hh
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hc (hp q).le)) (hl'.trans hu)
    · have hc : (a'.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hh
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hc (hp q).le)) (hl.trans hu')
  let J := Fin (r - 1)
  let Aouter := (j : J) → Fin (K (outer j))
  let loc : Unit ⊕ J → Fin r := Sum.elim (fun _ => first) outer
  have hloc : Function.Bijective loc := by
    constructor
    · intro u v huv
      cases u with
      | inl u =>
        cases v with
        | inl v => cases u; cases v; rfl
        | inr v =>
          have hv := congrArg Fin.val huv
          change 0 = v.val + 1 at hv
          omega
      | inr u =>
        cases v with
        | inl v =>
          have hv := congrArg Fin.val huv
          change u.val + 1 = 0 at hv
          omega
        | inr v =>
          congr 1
          apply Fin.ext
          have hv := congrArg Fin.val huv
          change u.val + 1 = v.val + 1 at hv
          omega
    · intro q
      by_cases hq : q.val = 0
      · exact ⟨Sum.inl (), Fin.ext hq.symm⟩
      · refine ⟨Sum.inr ⟨q.val - 1, ?_⟩, ?_⟩
        · change q.val - 1 < r - 1
          have := q.isLt
          omega
        · apply Fin.ext
          change q.val - 1 + 1 = q.val
          omega
  let locE : Unit ⊕ J ≃ Fin r := Equiv.ofBijective loc hloc
  have hprod {M : Type} [CommMonoid M] (f : Fin r → M) :
      (∏ q, f q) = f first * ∏ j : J, f (outer j) := by
    calc
      (∏ q, f q) = ∏ i : Unit ⊕ J, f (loc i) :=
        (Fintype.prod_equiv locE _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.prod_sum_type]; simp [loc]
  have hQ : Q = K first * Qo := hprod K
  let restr (a : (q : Fin r) → Fin (K q)) : Aouter := fun j => a (outer j)
  let assemble (k : Fin (K first)) (v : Aouter) : (q : Fin r) → Fin (K q) :=
    (Equiv.piCongrLeft (fun q => Fin (K q)) locE)
      (fun i => match i with | Sum.inl _ => k | Sum.inr j => v j)
  have hfirst (k : Fin (K first)) (v : Aouter) : assemble k v first = k := by
    have hh := (Equiv.piCongrLeft (fun q => Fin (K q)) locE).symm_apply_apply
      (fun i => match i with | Sum.inl _ => k | Sum.inr j => v j)
    exact congrFun hh (Sum.inl ())
  have houter (k : Fin (K first)) (v : Aouter) (j : J) :
      assemble k v (outer j) = v j := by
    have hh := (Equiv.piCongrLeft (fun q => Fin (K q)) locE).symm_apply_apply
      (fun i => match i with | Sum.inl _ => k | Sum.inr j => v j)
    exact congrFun hh (Sum.inr j)
  have hassemble (a : (q : Fin r) → Fin (K q)) : assemble (a first) (restr a) = a := by
    funext q
    obtain ⟨u, rfl⟩ := hloc.2 q
    cases u with
    | inl u => exact hfirst _ _
    | inr j => exact houter _ _ j
  let aEquiv : ((q : Fin r) → Fin (K q)) ≃ Fin (K first) × Aouter :=
    { toFun := fun a => (a first, restr a)
      invFun := fun kv => assemble kv.1 kv.2
      left_inv := hassemble
      right_inv := fun kv => Prod.ext (hfirst _ _) (funext (houter _ _)) }
  let par {n : ℕ} (a : Fin n) : Fin 2 := ⟨a.val % 2, by omega⟩
  let parity (v : Aouter) : Parity := fun j => par (v j)
  let active (x : UnitCube r) (v : Aouter) : Prop :=
    ∀ j : J, 0 < T (outer j) (v j) (x (outer j) : ℝ)
  let beta (v : Aouter) (j : J) : ℝ := (v j).val * h (outer j)
  let alpha (v : Aouter) (j : J) : ℝ := beta v j - h (outer j)
  let earlier (u v : Aouter) : Prop := ∃ j : J, (u j).val < (v j).val
  have hclear (x : UnitCube r) (v : Aouter) (hv : active x v) (j : J) :
      beta v j ≤ (x (outer j) : ℝ) := ((hsupport _ _ _).mp (hv j)).1.le
  have hprotect (x : UnitCube r) (u v : Aouter) (hu : active x u)
      (hpar : parity u = parity v) (huv : earlier u v) :
      ∃ j : J, (x (outer j) : ℝ) ≤ alpha v j := by
    obtain ⟨j, hj⟩ := huv
    have hm : (u j).val % 2 = (v j).val % 2 := congrArg Fin.val (congrFun hpar j)
    have hd : (u j).val + 2 ≤ (v j).val := by omega
    have hd' : ((u j).val : ℝ) + 2 ≤ (v j).val := by exact_mod_cast hd
    refine ⟨j, ((hsupport _ _ _).mp (hu j)).2.le.trans ?_⟩
    change (((u j).val : ℝ) + 1) * h (outer j) ≤ (v j).val * h (outer j) - h (outer j)
    linarith [mul_le_mul_of_nonneg_right hd' (hp (outer j)).le]
  let G (x : UnitCube r) (j : J) (g : Fin 2) : ℝ :=
    ∑ a : Fin (K (outer j)), if par a = g then T (outer j) a (x (outer j) : ℝ) else 0
  let coeff (b : ((q : Fin r) → Fin (K q)) → ℝ) (x : UnitCube r) (v : Aouter) : ℝ :=
    ∑ a : Fin (K first), b (assemble a v) * T first a (x first : ℝ)
  have hzero (q : Fin r) (a : Fin (K q)) (t : ℝ) (hn : ¬ 0 < T q a t) :
      T q a t = 0 := le_antisymm (le_of_not_gt hn) (hT q a t).1
  have hGactive (x : UnitCube r) (v : Aouter) (hv : active x v) (j : J) (g : Fin 2) :
      G x j g = if parity v j = g then T (outer j) (v j) (x (outer j) : ℝ) else 0 := by
    apply Finset.sum_eq_single (v j)
    · intro a _ ha
      rw [hzero _ _ _ (fun hpa => ha (hunique _ _ _ _ hpa (hv j)))]
      split <;> rfl
    · simp
  have terminal (b : ((q : Fin r) → Fin (K q)) → ℝ) (x : UnitCube r)
      (C : Parity → ℝ)
      (hC : ∀ v : Aouter, active x v → C (parity v) = coeff b x v) :
      (∑ a : (q : Fin r) → Fin (K q), b a * ∏ q, T q (a q) (x q : ℝ)) =
      ∑ tau : Parity, C tau * ∏ j : J, G x j (tau j) := by
    have hsum : (∑ a : (q : Fin r) → Fin (K q), b a * ∏ q, T q (a q) (x q : ℝ)) =
        ∑ v : Aouter, coeff b x v * ∏ j : J, T (outer j) (v j) (x (outer j) : ℝ) := by
      let e := aEquiv.trans (Equiv.prodComm (Fin (K first)) Aouter)
      calc
        _ = ∑ p : Aouter × Fin (K first),
            (b (assemble p.2 p.1) * T first p.2 (x first : ℝ)) *
              ∏ j : J, T (outer j) (p.1 j) (x (outer j) : ℝ) := by
          apply Fintype.sum_equiv e
          intro a
          change _ = (b (assemble (a first) (restr a)) * T first (a first) (x first : ℝ)) * _
          rw [hassemble, hprod, ← mul_assoc]
          rfl
        _ = _ := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro v _
          let p : ℝ := ∏ j : J, T (outer j) (v j) (x (outer j) : ℝ)
          let f (a : Fin (K first)) : ℝ := b (assemble a v) * T first a (x first : ℝ)
          change (∑ a, f a * p) = (∑ a, f a) * p
          exact (Finset.sum_mul Finset.univ f p).symm
    rw [hsum]
    by_cases hv : ∃ v : Aouter, active x v
    · obtain ⟨v, hv⟩ := hv
      have hleft : (∑ w : Aouter, coeff b x w * ∏ j : J, T (outer j) (w j) (x (outer j) : ℝ)) =
          coeff b x v * ∏ j : J, T (outer j) (v j) (x (outer j) : ℝ) := by
        apply Finset.sum_eq_single v
        · intro w _ hw
          have hwa : ¬ active x w := by
            intro hwa
            exact hw (funext fun j => hunique _ _ _ _ (hwa j) (hv j))
          change ¬ (∀ j : J, 0 < T (outer j) (w j) (x (outer j) : ℝ)) at hwa
          push_neg at hwa
          obtain ⟨j, hj⟩ := hwa
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (hzero _ _ _ (not_lt_of_ge hj)), mul_zero]
        · simp
      rw [hleft]
      symm
      calc
        _ = C (parity v) * ∏ j : J, G x j (parity v j) := by
          apply Finset.sum_eq_single (parity v)
          · intro tau _ ht
            have hne : ∃ j : J, parity v j ≠ tau j := by
              by_contra hh
              push_neg at hh
              exact ht (funext hh).symm
            obtain ⟨j, hj⟩ := hne
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hGactive x v hv, if_neg hj]), mul_zero]
          · simp
        _ = _ := by
          rw [hC v hv]
          congr 1
          exact Finset.prod_congr rfl (fun j _ => by rw [hGactive x v hv, if_pos rfl])
    · have hj : ∃ j : J, ∀ a : Fin (K (outer j)), T (outer j) a (x (outer j) : ℝ) = 0 := by
        by_contra hh
        push_neg at hh
        obtain ⟨v, hv'⟩ := Classical.axiomOfChoice hh
        exact hv ⟨v, fun j => lt_of_le_of_ne (hT _ _ _).1 (Ne.symm (hv' j))⟩
      obtain ⟨j, hj⟩ := hj
      have hgj (g : Fin 2) : G x j g = 0 := by simp [G, hj]
      have hl (v : Aouter) : (∏ l : J, T (outer l) (v l) (x (outer l) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hj (v j))
      have hrr (tau : Parity) : (∏ l : J, G x l (tau l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hgj (tau j))
      simp only [hl, hrr, mul_zero, Finset.sum_const_zero]
  let qOut := Fintype.card Outputs
  let s := r + qOut
  let W := 2 ^ r + 4 * r - 1
  let ix : Fin r → Fin s := Fin.castAdd qOut
  let iy : Fin qOut → Fin s := Fin.natAdd r
  let reg (o : Outputs) : Fin s := iy (outputIndex o)
  have hix : Function.Injective ix := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg (fun k : Fin s => k.val) hij
    exact hh
  have hiy : Function.Injective iy := by
    intro i j hij
    have hh := congrArg Fin.val hij
    change r + i.val = r + j.val at hh
    exact Fin.ext (by omega)
  have hreg : Function.Injective reg := fun _ _ hh => outputIndex.injective (hiy hh)
  have hdisj (i : Fin r) (j : Fin qOut) : ix i ≠ iy j := by
    intro hh
    have hh' := congrArg Fin.val hh
    change i.val = r + j.val at hh'
    have := i.isLt
    omega
  have hstate (k : Fin s) : (∃ i, ix i = k) ∨ (∃ j, iy j = k) := by
    by_cases hk : k.val < r
    · exact Or.inl ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · right
      have hks := k.isLt
      change k.val < r + qOut at hks
      refine ⟨⟨k.val - r, by omega⟩, Fin.ext ?_⟩
      change r + (k.val - r) = k.val
      omega
  have houtcard : qOut = 2 ^ (r - 1) * 2 + (r - 1) * 2 := by
    dsimp [qOut, Outputs, Parity]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi]
    simp [Finset.prod_const]
  have hqOut : 0 < qOut := by rw [houtcard]; positivity
  have hs : 0 < s := by dsimp [s]; omega
  have hsW : s + r + 1 = W := by
    have hh : r - 1 + 1 = r := by omega
    have hh' : 2 ^ (r - 1) * 2 = 2 ^ r := by rw [← pow_succ, hh]
    dsimp [s, W]
    rw [houtcard, hh']
    omega
  obtain ⟨A, _, hAw, _, hAf, _, hAx, hA0, _⟩ :=
    scanner_coordinate_wiring_71993a05.1 r s (by omega) hs ix hix
  obtain ⟨_, Z, _, hZw, _, hZf, _, _, hZ⟩ :=
    scanner_coordinate_wiring_71993a05.1 qOut s hqOut hs iy hiy
  let key (v : Aouter) : ℕ := ∑ j : J, (v j).val
  let rows : List Aouter := Finset.univ.toList.mergeSort (fun u v => decide (key u ≤ key v))
  have hrowsPerm : rows.Perm (Finset.univ : Finset Aouter).toList := List.mergeSort_perm _ _
  have hrowsNodup : rows.Nodup := hrowsPerm.nodup_iff.mpr (Finset.nodup_toList _)
  have hrowsMem (v : Aouter) : v ∈ rows := hrowsPerm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hkey (u v : Aouter) (hne : u ≠ v) (hk : key u ≤ key v) : earlier u v := by
    by_contra hh
    have hle (j : J) : (v j).val ≤ (u j).val := by
      exact Nat.le_of_not_gt (fun hj => hh ⟨j, hj⟩)
    have hex : ∃ j : J, (v j).val < (u j).val := by
      by_contra hnx
      apply hne
      funext j
      apply Fin.ext
      exact le_antisymm (Nat.le_of_not_gt (fun hlt => hnx ⟨j, hlt⟩)) (hle j)
    obtain ⟨j, hj⟩ := hex
    exact (not_lt_of_ge hk) (Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ _, hj⟩)
  have hrowsSorted : rows.Pairwise (fun u v => key u ≤ key v) := by
    have hh := List.pairwise_mergeSort (le := fun u v : Aouter => decide (key u ≤ key v))
      (fun u v w huv hvw => by simpa using (le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw) : key u ≤ key w))
      (fun u v => by simp [le_total (key u) (key v)]) (Finset.univ : Finset Aouter).toList
    simpa only [decide_eq_true_eq] using hh
  let slope (j : J) := Real.sqrt (h (outer j))
  let gGeometry (j : J) := Real.sqrt (1 + h (outer j))
  let gReset := Real.sqrt (1 + R2)
  let gWrite := Real.sqrt (1 + 4 * E ^ 2 / h first ^ 2 + R2)
  let midpoint (q : Fin r) (a : Fin (K q)) := ((a.val : ℝ) + 1 / 2) * h q
  have hgeom (j : J) (a : Fin (K (outer j))) :
      ∃ N : VectorReLUNet 2 2 2,
        N.width ≤ 5 ∧ N.ssnp ≤ gGeometry j ∧
        ∀ H z : ℝ, 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
          N.eval ![H,z] = ![max H (B j * T (outer j) a z), z] := by
    obtain ⟨Phi, hPhi, heval⟩ :=
      PaperProofTasks.job_paper_7a58f8b2547041b7a75601b439ce68cb.Statlib.Imported.paper_7a58f8b2547041b7a75601b439ce68cb
        (slope j) (midpoint (outer j) a) (h (outer j)) (by dsimp [slope]; positivity) (hp _)
    rcases hPhi with ⟨_, _, M, hw, hnorm, heq⟩
    let N : VectorReLUNet 2 2 2 :=
      ⟨M.p, M.inputWidth, M.outputWidth, M.positiveWidth, M.weight, M.bias⟩
    have hh : (slope j)^2 = h (outer j) := Real.sq_sqrt (hp _).le
    refine ⟨N, ?_, ?_, ?_⟩
    · change Finset.univ.sup (fun k : Fin 4 => N.p k.val) ≤ 5
      exact Finset.sup_le (fun k _ => hw k)
    · rw [show gGeometry j = Real.sqrt (1 + (slope j)^2) by rw [hh]]
      exact hnorm
    · intro H z hH hz
      have he := (heval H z hH hz).2
      have hfun : N.eval = Phi := by exact heq.symm
      rw [hfun, he]
      have ha (w : ℝ) : max w 0 + max (-w) 0 = |w| := by
        rcases le_total 0 w with hw | hw
        · rw [max_eq_left hw, max_eq_right (by linarith : -w ≤ 0), abs_of_nonneg hw, add_zero]
        · rw [max_eq_right hw, max_eq_left (by linarith : 0 ≤ -w), abs_of_nonpos hw, zero_add]
      have ht : PaperProofTasks.job_paper_7a58f8b2547041b7a75601b439ce68cb.Statlib.Imported.TentInsertion.tentProfile
          (midpoint (outer j) a) (h (outer j)) z = profile (outer j) a z := by
        change h (outer j) / 2 - max (z - midpoint (outer j) a) 0 -
          max (midpoint (outer j) a - z) 0 = h (outer j) / 2 - |z - midpoint (outer j) a|
        have hh' := ha (z - midpoint (outer j) a)
        rw [show -(z - midpoint (outer j) a) = midpoint (outer j) a - z by ring] at hh'
        linarith
      have hscale : B j * (2 / h (outer j)) = slope j := by
        have he' : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        change (h (outer j)) ^ (3 / 2 : ℝ) / 2 * (2 / h (outer j)) = Real.sqrt (h (outer j))
        rw [he', Real.rpow_add (hp _), Real.rpow_one, Real.sqrt_eq_rpow]
        field_simp [(hp (outer j)).ne']
      have hpos : 0 ≤ slope j := by dsimp [slope]; positivity
      have hBT : B j * T (outer j) a z = max 0 (slope j * profile (outer j) a z) := by
        change B j * ((2 / h (outer j)) * max 0 (profile (outer j) a z)) = _
        rw [← mul_assoc, hscale, mul_max_of_nonneg _ _ hpos, mul_zero]
      rw [ht, hBT, ← max_assoc, max_eq_left hH]
  let Mcoef (j : J) := E / h (outer j)
  let mask (v : Aouter) (z : Fin r → ℝ) :=
    ∑ j : J, Mcoef j * max (beta v j - z (outer j)) 0
  have hgap (v : Aouter) (j : J) : beta v j - alpha v j = h (outer j) := by
    dsimp [alpha]
    ring
  have hgapos (v : Aouter) (j : J) : alpha v j < beta v j := sub_pos.mp ((hgap v j).symm ▸ hp _)
  have hMcoef (j : J) : 0 ≤ Mcoef j := div_nonneg hE.le (hp _).le
  have hMsum : (∑ j : J, (Mcoef j)^2) = R2 := by
    change (∑ j : J, (E / h (outer j))^2) = ∑ j : J, E^2 / h (outer j)^2
    simp only [div_pow]
  let prepend (H : ℝ) (z : J → ℝ) : Fin r → ℝ :=
    Sum.elim (fun _ => H) z ∘ locE.symm
  have hpfirst (H : ℝ) (z : J → ℝ) : prepend H z first = H := by
    change (Sum.elim (fun _ : Unit => H) z) (locE.symm (locE (Sum.inl ()))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hpouter (H : ℝ) (z : J → ℝ) (j : J) : prepend H z (outer j) = z j := by
    change (Sum.elim (fun _ : Unit => H) z) (locE.symm (locE (Sum.inr j))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hreset (v : Aouter) : ∃ N : VectorReLUNet r r 2,
      N.width ≤ 2*r+1 ∧ N.ssnp ≤ gReset ∧
      ∀ H (z : Fin r → ℝ), H ∈ Set.Icc (0 : ℝ) E →
        (∀ j : J, z (outer j) ∈ Set.Icc (0 : ℝ) 1) →
        N.eval (prepend H (fun j => z (outer j))) =
          prepend (min H (mask v z)) (fun j => z (outer j)) := by
    obtain ⟨Phi, hPhi, hPhiEval⟩ :=
      PaperProofTasks.job_paper_b1494e9f4ee441d9be0db875d7408367.Statlib.Imported.paper_b1494e9f4ee441d9be0db875d7408367
        r hr E hE.le (alpha v) (beta v) (hgapos v)
    rcases hPhi with ⟨_, _, M, hw, hnorm, heq⟩
    let N : VectorReLUNet r r 2 := ⟨M.p, M.inputWidth, M.outputWidth, M.positiveWidth, M.weight, M.bias⟩
    refine ⟨N, Finset.sup_le (fun k _ => hw k), ?_, ?_⟩
    · simp only [hgap] at hnorm
      change N.ssnp ≤ Real.sqrt (1 + R2)
      have hh : (∑ j : J, (E / h (outer j))^2) = R2 := hMsum
      rw [hh, Real.sq_sqrt hR] at hnorm
      exact hnorm
    · intro H z hH hz
      have hN : N.eval = Phi := heq.symm
      have hprep (L : ℝ) (w : J → ℝ) :
          PaperProofTasks.job_paper_b1494e9f4ee441d9be0db875d7408367.Statlib.Imported.MultivariateReset.prepend hr L w = prepend L w := by
        funext i
        obtain ⟨k, rfl⟩ := hloc.2 i
        cases k with
        | inl u =>
          cases u
          change _ = prepend L w first
          rw [hpfirst]
          rfl
        | inr j =>
          change _ = prepend L w (outer j)
          rw [hpouter]
          rfl
      have he := (hPhiEval H (fun j => z (outer j)) hH hz).1
      simp only [hgap, hprep] at he
      rw [hN]
      exact he
  let dWrite (A : ℝ) := 2 * A / h first
  have hwrite (v : Aouter) (a : Fin (K first)) (A : ℝ) (hA : A ∈ Set.Icc (0 : ℝ) E) :
      ∃ N : VectorReLUNet (r + 1) (r + 1) 2,
        N.width ≤ 2*r+2 ∧ N.ssnp ≤ gWrite ∧
        ∀ H (z : Fin r → ℝ), 0 ≤ H → (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
          N.eval (Fin.cons H z) =
            Fin.cons (max H (A * T first a (z first) - mask v z)) z := by
    have hcs : 0 ≤ dWrite A := div_nonneg (mul_nonneg (by norm_num) hA.1) (hp _).le
    have hpeak (j : J) :
        PaperProofTasks.job_paper_ed50745a2f304546bb7f678c2f40461a.Statlib.Imported.MaskedTent.positiveTentLInf
          (dWrite A) (midpoint first a) (h first) ≤ ENNReal.ofReal (Mcoef j * (beta v j - alpha v j)) := by
      rw [hgap, show Mcoef j * h (outer j) = E by dsimp [Mcoef]; field_simp [(hp _).ne']]
      unfold PaperProofTasks.job_paper_ed50745a2f304546bb7f678c2f40461a.Statlib.Imported.MaskedTent.positiveTentLInf
      rw [MeasureTheory.eLpNorm_exponent_top]
      apply MeasureTheory.eLpNormEssSup_le_of_ae_bound
      apply Filter.Eventually.of_forall
      intro z
      change |max (dWrite A * (h first / 2 - max (z - midpoint first a) 0 -
        max (midpoint first a - z) 0)) 0| ≤ E
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le _ hE.le
      calc
        _ ≤ dWrite A * (h first / 2) := mul_le_mul_of_nonneg_left (by
          linarith [le_max_right (z - midpoint first a) (0 : ℝ),
            le_max_right (midpoint first a - z) (0 : ℝ)]) hcs
        _ = A := by dsimp [dWrite]; field_simp [(hp first).ne']
        _ ≤ E := hA.2
    obtain ⟨Phi, hPhi, hPhiEval⟩ :=
      PaperProofTasks.job_paper_ed50745a2f304546bb7f678c2f40461a.Statlib.Imported.paper_ed50745a2f304546bb7f678c2f40461a
        r hr (dWrite A) (midpoint first a) (h first) hcs (hp _) Mcoef (alpha v) (beta v)
          hMcoef (hgapos v) hpeak
    rcases hPhi with ⟨_, _, M, hw, hnorm, heq⟩
    let N : VectorReLUNet (r+1) (r+1) 2 := ⟨M.p, M.inputWidth, M.outputWidth, M.positiveWidth, M.weight, M.bias⟩
    refine ⟨N, Finset.sup_le (fun k _ => hw k), ?_, ?_⟩
    · have hsquare : (dWrite A)^2 ≤ 4 * E^2 / h first ^ 2 := by
        have hc : dWrite A ≤ 2 * E / h first := by
          apply div_le_div_of_nonneg_right _ (hp _).le
          linarith [hA.2]
        calc
          _ ≤ (2 * E / h first)^2 := by nlinarith
          _ = _ := by ring
      have hn0 : 0 ≤ (dWrite A)^2 + R2 := by positivity
      rw [hMsum, Real.sq_sqrt hn0] at hnorm
      exact le_trans hnorm (Real.sqrt_le_sqrt (by linarith))
    · intro H z hH hz
      have hN : N.eval = Phi := heq.symm
      rw [hN, (hPhiEval H z hH hz).1]
      congr 1
      change H + max (dWrite A * (h first / 2 - max (z first - midpoint first a) 0 -
        max (midpoint first a - z first) 0) - mask v z - H) 0 = _
      have habs : max (z first - midpoint first a) 0 + max (midpoint first a - z first) 0 =
          |z first - midpoint first a| := by
        rcases le_total (midpoint first a) (z first) with hh | hh
        · rw [max_eq_left (sub_nonneg.mpr hh), max_eq_right (sub_nonpos.mpr hh),
            abs_of_nonneg (sub_nonneg.mpr hh), add_zero]
        · rw [max_eq_right (sub_nonpos.mpr hh), max_eq_left (sub_nonneg.mpr hh),
            abs_of_nonpos (sub_nonpos.mpr hh), zero_add]; ring
      rw [show h first / 2 - max (z first - midpoint first a) 0 - max (midpoint first a - z first) 0 =
        profile first a (z first) by change _ = _ - |z first - midpoint first a|; linarith]
      have hm : 0 ≤ mask v z := by
        dsimp [mask]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hMcoef j) (le_max_right _ _)
      change H + max (dWrite A * profile first a (z first) - mask v z - H) 0 =
        max H (A * ((2 / h first) * max 0 (profile first a (z first))) - mask v z)
      have hmul : A * (2 / h first) = dWrite A := by dsimp [dWrite]; ring
      rw [← mul_assoc, hmul, mul_max_of_nonneg _ _ hcs, mul_zero]
      rcases le_total 0 (dWrite A * profile first a (z first)) with hp' | hp'
      · rw [max_eq_right hp']
        rcases le_total H (dWrite A * profile first a (z first) - mask v z) with hh | hh
        · rw [max_eq_left (sub_nonneg.mpr hh), max_eq_right hh]; ring
        · rw [max_eq_right (sub_nonpos.mpr hh), max_eq_left hh, add_zero]
      · rw [max_eq_left hp', max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
  let Geo := (j : J) × Fin (K (outer j))
  let Act := Fin 2 × Option (Fin (K first))
  let Step := Geo ⊕ (Aouter × Act)
  let geo : List Geo := Finset.univ.toList
  let cells : List (Fin (K first)) := Finset.univ.toList
  let signs : List (Fin 2) := Finset.univ.toList
  let ops (d : Fin 2) : List Act := (d, none) :: cells.map (fun a => (d, some a))
  let rowOps : List Act := signs.flatMap ops
  let schedule : List Step := geo.map Sum.inl ++
    rows.flatMap (fun v => rowOps.map (fun a => Sum.inr (v,a)))
  have hcross (U V : Type) (l : List U) (p : List V) (hl : l.Nodup) (hp' : p.Nodup) :
      (l.flatMap (fun u => p.map (fun v => (u,v)))).Nodup := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.nodup_cons] at hl
      change ((p.map (fun v => (u,v))) ++ l.flatMap (fun w => p.map (fun v => (w,v)))).Nodup
      refine List.nodup_append.mpr ⟨hp'.map (fun _ _ h => congrArg Prod.snd h), ih hl.2, ?_⟩
      intro a ha b hb he
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
      have he' : u = w := congrArg Prod.fst he
      exact hl.1 (he' ▸ hw)
  have hrowOpsN : rowOps.Nodup := by
    have hn : (none :: cells.map some).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, (Finset.nodup_toList _).map (by intro _ _ h; simpa using h)⟩
      simp
    simpa only [rowOps, ops, List.map_cons, List.map_map, Function.comp_apply] using
      hcross _ _ signs _ (Finset.nodup_toList _) hn
  have hrowOpsM (a : Act) : a ∈ rowOps := by
    obtain ⟨d,a⟩ := a
    apply List.mem_flatMap.mpr
    refine ⟨d, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    cases a with
    | none => simp [ops]
    | some a => simp [ops, cells, Finset.mem_toList]
  have hschN : schedule.Nodup := by
    have hrw := hcross _ _ rows rowOps hrowsNodup hrowOpsN
    have hrw' : (rows.flatMap (fun v => rowOps.map (fun a => (Sum.inr (v,a) : Step)))).Nodup := by
      simpa only [List.map_flatMap, List.map_map, Function.comp_apply] using
        hrw.map (fun _ _ h => Sum.inr.inj h : Function.Injective (Sum.inr : Aouter × Act → Step))
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map (fun _ _ h => Sum.inl.inj h), hrw', ?_⟩
    intro a ha b hb he
    obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
    cases he
  have hschM (a : Step) : a ∈ schedule := by
    apply List.mem_append.mpr
    cases a with
    | inl a => exact Or.inl (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    | inr a => exact Or.inr (List.mem_flatMap.mpr ⟨a.1, hrowsMem _, List.mem_map.mpr ⟨a.2, hrowOpsM _, rfl⟩⟩)
  let m := schedule.length
  have hschFin : schedule.toFinset = Finset.univ := by
    ext a
    simp [hschM]
  have hDepth : m = (∑ j : J, K (outer j)) + 2 * Qo + 2 * Q := by
    change schedule.length = _
    rw [← List.toFinset_card_of_nodup hschN, hschFin, Finset.card_univ]
    dsimp [Step, Geo, Act, Aouter]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_prod, Fintype.card_option,
      Fintype.card_pi]
    simp only [Fintype.card_fin, ← show Qo = ∏ j : J, K (outer j) from rfl, hQ]
    ring
  let baseBound : Step → ℝ := Sum.elim (fun a => gGeometry a.1)
    (fun p => p.2.2.elim gReset (fun _ => gWrite))
  let c (i : Fin m) : ℝ := Real.sqrt (baseBound (schedule.get i))
  have hgG (j : J) : 1 ≤ gGeometry j := Real.one_le_sqrt.mpr (by linarith [hp (outer j)])
  have hgR : 1 ≤ gReset := Real.one_le_sqrt.mpr (by linarith)
  have hgW : 1 ≤ gWrite := Real.one_le_sqrt.mpr (by
    have hh : 0 ≤ 4 * E^2 / h first ^ 2 := by positivity
    linarith)
  have hbase (a : Step) : 1 ≤ baseBound a := by
    rcases a with a | ⟨v,d,o⟩
    · exact hgG _
    · cases o with
      | none => exact hgR
      | some a => exact hgW
  have hc (i : Fin m) : 1 ≤ c i := Real.one_le_sqrt.mpr (hbase _)
  have hcSq (i : Fin m) : (c i)^2 = baseBound (schedule.get i) :=
    Real.sq_sqrt (le_trans (by norm_num) (hbase _))
  have hmapSchedule : (List.finRange m).map schedule.get = schedule := by
    rw [← List.ofFn_id, List.map_ofFn]
    exact List.ofFn_get _
  have hfullProd : (∏ i : Fin m, (c i)^2) =
      (∏ j : J, Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2)) *
        (1 + R2)^Qo * (1 + 4 * E^2 / h first ^ 2 + R2)^Q := by
    calc
      _ = ∏ a : Step, baseBound a := by
        rw [show (∏ i : Fin m, (c i)^2) = ∏ i : Fin m, baseBound (schedule.get i) from
          Finset.prod_congr rfl (fun i _ => hcSq i)]
        rw [← List.prod_ofFn]
        have hh := congrArg (List.map baseBound) (List.ofFn_get schedule)
        rw [List.map_ofFn] at hh
        change List.ofFn (fun i => baseBound (schedule.get i)) = schedule.map baseBound at hh
        rw [hh, ← List.prod_toFinset _ hschN, hschFin]
      _ = _ := by
        rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_prod_type]
        have hgeomProd (j : J) : (∏ a : Fin (K (outer j)), baseBound (Sum.inl ⟨j,a⟩)) =
            Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2) := by
          change (∏ _a : Fin (K (outer j)), gGeometry j) = _
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          change (Real.sqrt (1 + h (outer j))) ^ K (outer j) = _
          have hx : 0 ≤ 1 + h (outer j) := by linarith [hp (outer j)]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
          change (1 + h (outer j)) ^ ((1 / 2 : ℝ) * (K (outer j) : ℝ)) =
            (1 + h (outer j)) ^ ((K (outer j) : ℝ) / 2)
          congr 1
          ring
        rw [show (∏ j : J, ∏ a : Fin (K (outer j)), baseBound (Sum.inl ⟨j,a⟩)) = _ from
          Finset.prod_congr rfl (fun j _ => hgeomProd j)]
        have hact (v : Aouter) : (∏ a : Act, baseBound (Sum.inr (v,a))) =
            (1 + R2) * (1 + 4 * E^2 / h first ^ 2 + R2) ^ K first := by
          rw [Fintype.prod_prod_type]
          have hopt (d : Fin 2) : (∏ o : Option (Fin (K first)), baseBound (Sum.inr (v,d,o))) =
              gReset * gWrite ^ K first := by
            rw [Fintype.prod_option]
            change gReset * (∏ _a : Fin (K first), gWrite) = _
            simp [Finset.prod_const]
          simp only [hopt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [mul_pow, ← pow_mul, mul_comm (K first) 2, pow_mul]
          change (Real.sqrt (1 + R2))^2 * ((Real.sqrt (1 + 4 * E^2 / h first ^ 2 + R2))^2) ^ K first = _
          rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + R2), Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * E^2 / h first ^ 2 + R2)]
        have hcardOuter : Fintype.card Aouter = Qo := by
          change Fintype.card ((j : J) → Fin (K (outer j))) = ∏ j : J, K (outer j)
          rw [Fintype.card_pi]
          simp only [Fintype.card_fin]
        simp only [hact, Finset.prod_const, Finset.card_univ, hcardOuter]
        rw [mul_pow, ← pow_mul, ← hQ, mul_assoc]
  obtain ⟨g, hg0, hgProd, hchain⟩ := common_layer_bounds_serial_chain_9993143d m c hc
  refine ⟨2 * m, g, ?_, hg0, hgProd.trans_eq hfullProd, ?_⟩
  · rw [hDepth]
    change 2 * ((∑ j : J, K (outer j)) + 2 * Qo + 2 * Q) ≤
      2 * (∑ j : J, K (outer j)) + 4 * Qo + 4 * Q
    omega
  intro b hb
  let value (d : Fin 2) (a : (q : Fin r) → Fin (K q)) := max 0 (if d = 0 then b a else -b a)
  have hvalue (d : Fin 2) (a : (q : Fin r) → Fin (K q)) : value d a ∈ Set.Icc (0 : ℝ) E := by
    refine ⟨le_max_left _ _, max_le hE.le ?_⟩
    split
    · exact (le_abs_self _).trans (hb a)
    · exact (neg_le_abs _).trans (hb a)
  let target : Step → Outputs := Sum.elim
    (fun a => Sum.inr (a.1, par a.2)) (fun p => Sum.inl (parity p.1, p.2.1))
  let next (a : Step) (z : Fin r → ℝ) (H : ℝ) : ℝ :=
    match a with
    | Sum.inl ⟨j,k⟩ => max H (B j * T (outer j) k (z (outer j)))
    | Sum.inr (v,d,none) => min H (mask v z)
    | Sum.inr (v,d,some k) => max H (value d (assemble k v) * T first k (z first) - mask v z)
  let update (a : Step) (w : Fin s → ℝ) : Fin s → ℝ :=
    Function.update w (reg (target a)) (next a (w ∘ ix) (w (reg (target a))))
  let Good (w : Fin s → ℝ) : Prop :=
    (∀ i : Fin r, w (ix i) ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ p : Parity × Fin 2, w (reg (Sum.inl p)) ∈ Set.Icc (0 : ℝ) E) ∧
    (∀ p : J × Fin 2, w (reg (Sum.inr p)) ∈ Set.Icc (0 : ℝ) (B p.1))
  have hGood0 (w : Fin s → ℝ) (hw : Good w) (j : Fin s) : 0 ≤ w j := by
    rcases hstate j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (hw.1 i).1
    · have he : reg (outputIndex.symm i) = iy i := congrArg iy (outputIndex.apply_symm_apply i)
      rw [← he]
      cases hh : outputIndex.symm i with
      | inl p => exact (hw.2.1 p).1
      | inr p => exact (hw.2.2 p).1
  have hMask0 (v : Aouter) (z : Fin r → ℝ) : 0 ≤ mask v z :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hMcoef j) (le_max_right _ _))
  have hMaskClear (x : UnitCube r) (v : Aouter) (hv : active x v) :
      mask v (fun q => (x q : ℝ)) = 0 := by
    dsimp [mask]
    apply Finset.sum_eq_zero
    intro j _
    rw [max_eq_right (sub_nonpos.mpr (hclear x v hv j)), mul_zero]
  have hMaskProtect (x : UnitCube r) (u v : Aouter) (hu : active x u)
      (he : parity u = parity v) (hh : earlier u v) : E ≤ mask v (fun q => (x q : ℝ)) := by
    obtain ⟨j, hj⟩ := hprotect x u v hu he hh
    have hj' : h (outer j) ≤ beta v j - (x (outer j) : ℝ) := by
      change (x (outer j) : ℝ) ≤ beta v j - h (outer j) at hj
      linarith
    calc
      E = Mcoef j * h (outer j) := by dsimp [Mcoef]; field_simp [(hp _).ne']
      _ ≤ Mcoef j * max (beta v j - (x (outer j) : ℝ)) 0 :=
        mul_le_mul_of_nonneg_left (hj'.trans (le_max_left _ _)) (hMcoef j)
      _ ≤ _ := by
        change _ ≤ ∑ l : J, Mcoef l * max (beta v l - (x (outer l) : ℝ)) 0
        exact Finset.single_le_sum
          (f := fun l : J => Mcoef l * max (beta v l - (x (outer l) : ℝ)) 0)
          (fun l _ => mul_nonneg (hMcoef l) (le_max_right _ _)) (Finset.mem_univ j)
  have hnext (a : Step) (w : Fin s → ℝ) (hw : Good w) :
      match target a with
      | Sum.inl _ => next a (w ∘ ix) (w (reg (target a))) ∈ Set.Icc (0 : ℝ) E
      | Sum.inr p => next a (w ∘ ix) (w (reg (target a))) ∈ Set.Icc (0 : ℝ) (B p.1) := by
    rcases a with ⟨j,k⟩ | ⟨v,d,o⟩
    · have hH := hw.2.2 (j,par k)
      have ht := hT (outer j) k (w (ix (outer j)))
      change max _ (B j * T (outer j) k (w (ix (outer j)))) ∈ Set.Icc (0 : ℝ) (B j)
      exact ⟨hH.1.trans (le_max_left _ _), max_le hH.2
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (hB j).le)⟩
    · have hH := hw.2.1 (parity v,d)
      cases o with
      | none => exact ⟨le_min hH.1 (hMask0 _ _), (min_le_left _ _).trans hH.2⟩
      | some k =>
        have ht := hT first k (w (ix first))
        have hv := hvalue d (assemble k v)
        have hbound' : value d (assemble k v) * T first k (w (ix first)) ≤ E := by
          calc
            _ ≤ value d (assemble k v) * 1 := mul_le_mul_of_nonneg_left ht.2 hv.1
            _ = value d (assemble k v) := mul_one _
            _ ≤ E := hv.2
        refine ⟨hH.1.trans (le_max_left _ _), max_le hH.2 ?_⟩
        exact (sub_le_self _ (hMask0 _ _)).trans hbound'
  have hUpdX (a : Step) (w : Fin s → ℝ) (i : Fin r) : update a w (ix i) = w (ix i) :=
    Function.update_of_ne (hdisj i _) _ _
  have hUpdY (a : Step) (w : Fin s → ℝ) (o : Outputs) :
      update a w (reg o) = if o = target a then next a (w ∘ ix) (w (reg o)) else w (reg o) := by
    by_cases he : o = target a
    · subst o; simp [update]
    · rw [if_neg he]
      exact Function.update_of_ne (fun hh => he (hreg hh)) _ _
  have hGoodUpd (a : Step) (w : Fin s → ℝ) (hw : Good w) : Good (update a w) := by
    refine ⟨fun i => by rw [hUpdX]; exact hw.1 i, ?_, ?_⟩
    · intro p
      rw [hUpdY]
      split
      · rename_i he
        have hh := hnext a w hw
        rw [← he] at hh
        exact hh
      · exact hw.2.1 p
    · intro p
      rw [hUpdY]
      split
      · rename_i he
        have hh := hnext a w hw
        rw [← he] at hh
        exact hh
      · exact hw.2.2 p
  have lift (a : Step) (t : ℕ) (ht : 0 < t) (e : Fin t → Fin s) (he : Function.Injective e)
      (N : VectorReLUNet t t 2) (hnc : ∃ x y, N.eval x ≠ N.eval y)
      (hwN : N.width + (s-t) ≤ W) (hbN : N.ssnp ≤ baseBound a)
      (hh : ∀ w, Good w → (∀ i, update a w (e i) = N.eval (w ∘ e) i) ∧
        (∀ j, j ∉ Set.range e → update a w j = w j)) :
      ∃ F : VectorReLUNet s s 2, F.width ≤ W ∧
        F.layerSSNP 0 ≤ Real.sqrt (baseBound a) ∧ F.layerSSNP 1 ≤ 1 ∧
        F.layerSSNP 2 ≤ Real.sqrt (baseBound a) ∧ ∀ w, Good w → F.eval w = update a w := by
    let C := Real.sqrt (baseBound a)
    have hc' : 1 ≤ C := Real.one_le_sqrt.mpr (hbase a)
    have hc'' : C^2 = baseBound a := Real.sq_sqrt (le_trans (by norm_num) (hbase a))
    obtain ⟨F, hwF, h0, h1, h2, hev⟩ := scanner_coordinate_wiring_71993a05.2
      t s ht hs e he N hnc C hc' (by rw [hc'']; exact hbN)
    refine ⟨F, hwF.trans hwN, h0, h1, h2, ?_⟩
    intro w hw
    have hv := hev w (fun j _ => hGood0 w hw j)
    have hu := hh w hw
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact (hv.1 i).trans (hu.1 i).symm
    · exact (hv.2 j hj).trans (hu.2 j hj).symm
  have liftGeo (j : J) (k : Fin (K (outer j))) :
      ∃ F : VectorReLUNet s s 2, F.width ≤ W ∧
        F.layerSSNP 0 ≤ Real.sqrt (baseBound (Sum.inl ⟨j,k⟩)) ∧ F.layerSSNP 1 ≤ 1 ∧
        F.layerSSNP 2 ≤ Real.sqrt (baseBound (Sum.inl ⟨j,k⟩)) ∧
        ∀ w, Good w → F.eval w = update (Sum.inl ⟨j,k⟩) w := by
    let o : Outputs := Sum.inr (j, par k)
    let e : Fin 2 → Fin s := ![reg o, ix (outer j)]
    have he0 : e 0 = reg o := rfl
    have he1 : e 1 = ix (outer j) := rfl
    have he : Function.Injective e := by
      intro i l hh
      fin_cases i <;> fin_cases l
      · rfl
      · exact ((hdisj (outer j) _).symm hh).elim
      · exact (hdisj (outer j) _ hh).elim
      · rfl
    obtain ⟨N,hwn,hbn,hen⟩ := hgeom j k
    have hnc : ∃ x y, N.eval x ≠ N.eval y := by
      refine ⟨![0,0], ![0,1], ?_⟩
      intro hh
      rw [hen 0 0 le_rfl (by norm_num), hen 0 1 le_rfl (by norm_num)] at hh
      have hh' : (0 : ℝ) = 1 := congrFun hh (1 : Fin 2)
      norm_num at hh'
    apply lift (Sum.inl ⟨j,k⟩) 2 (by omega) e he N hnc (by omega) hbn
    intro w hw
    have hwi : w ∘ e = ![w (reg o), w (ix (outer j))] := by
      funext i
      fin_cases i <;> rfl
    rw [hwi, hen _ _ (hw.2.2 (j,par k)).1 (hw.1 (outer j))]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact Function.update_self _ _ _
      · exact hUpdX _ _ _
    · intro l hl
      exact Function.update_of_ne (fun hh => hl ⟨0, he0.trans hh.symm⟩) _ _
  have liftReset (v : Aouter) (d : Fin 2) :
      ∃ F : VectorReLUNet s s 2, F.width ≤ W ∧
        F.layerSSNP 0 ≤ Real.sqrt (baseBound (Sum.inr (v,d,none))) ∧ F.layerSSNP 1 ≤ 1 ∧
        F.layerSSNP 2 ≤ Real.sqrt (baseBound (Sum.inr (v,d,none))) ∧
        ∀ w, Good w → F.eval w = update (Sum.inr (v,d,none)) w := by
    let o : Outputs := Sum.inl (parity v,d)
    let e : Fin r → Fin s := Sum.elim (fun _ : Unit => reg o) (ix ∘ outer) ∘ locE.symm
    have e0 : e first = reg o := by
      change Sum.elim (fun _ : Unit => reg o) (ix ∘ outer) (locE.symm (locE (Sum.inl ()))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have ej (j : J) : e (outer j) = ix (outer j) := by
      change Sum.elim (fun _ : Unit => reg o) (ix ∘ outer) (locE.symm (locE (Sum.inr j))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have he : Function.Injective e := by
      intro i l hh
      obtain ⟨i', rfl⟩ := hloc.2 i
      obtain ⟨l', rfl⟩ := hloc.2 l
      rcases i' with i' | i' <;> rcases l' with l' | l'
      · rfl
      · change e first = e (outer l') at hh
        rw [e0, ej] at hh
        exact (hdisj _ _ hh.symm).elim
      · change e (outer i') = e first at hh
        rw [ej, e0] at hh
        exact (hdisj _ _ hh).elim
      · change e (outer i') = e (outer l') at hh
        rw [ej, ej] at hh
        exact hix hh
    obtain ⟨N,hwn,hbn,hen⟩ := hreset v
    have hnc : ∃ x y, N.eval x ≠ N.eval y := by
      refine ⟨prepend 0 (fun _ => 0), prepend 0 (fun _ => 1), ?_⟩
      intro hh
      rw [hen 0 (fun _ => 0) ⟨le_rfl,hE.le⟩ (fun _ => by norm_num),
        hen 0 (fun _ => 1) ⟨le_rfl,hE.le⟩ (fun _ => by norm_num)] at hh
      let j : J := ⟨0, by change 0 < r - 1; omega⟩
      have hh' := congrFun hh (outer j)
      rw [hpouter, hpouter] at hh'
      norm_num at hh'
    apply lift (Sum.inr (v,d,none)) r (by omega) e he N hnc (by omega) hbn
    intro w hw
    have hwi : w ∘ e = prepend (w (reg o)) (fun j => w (ix (outer j))) := by
      funext i
      obtain ⟨i', rfl⟩ := hloc.2 i
      rcases i' with u | j
      · change w (e first) = prepend _ _ first
        rw [e0, hpfirst]
      · change w (e (outer j)) = prepend _ _ (outer j)
        rw [ej, hpouter]
    have hEval := hen _ (w ∘ ix) (hw.2.1 (parity v,d)) (fun j => hw.1 (outer j))
    change N.eval (prepend (w (reg o)) (fun j => w (ix (outer j)))) = _ at hEval
    rw [hwi, hEval]
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨i', rfl⟩ := hloc.2 i
      rcases i' with u | j
      · change update _ w (e first) = prepend _ _ first
        rw [e0, hpfirst]
        exact Function.update_self _ _ _
      · change update _ w (e (outer j)) = prepend _ _ (outer j)
        rw [ej, hpouter, hUpdX]
        rfl
    · intro l hl
      exact Function.update_of_ne (fun hh => hl ⟨first, e0.trans hh.symm⟩) _ _
  have liftWrite (v : Aouter) (d : Fin 2) (k : Fin (K first)) :
      ∃ F : VectorReLUNet s s 2, F.width ≤ W ∧
        F.layerSSNP 0 ≤ Real.sqrt (baseBound (Sum.inr (v,d,some k))) ∧ F.layerSSNP 1 ≤ 1 ∧
        F.layerSSNP 2 ≤ Real.sqrt (baseBound (Sum.inr (v,d,some k))) ∧
        ∀ w, Good w → F.eval w = update (Sum.inr (v,d,some k)) w := by
    let o : Outputs := Sum.inl (parity v,d)
    let e : Fin (r+1) → Fin s := Fin.cons (reg o) ix
    have he : Function.Injective e := by
      intro i l hh
      induction i using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero => rfl
        | succ j => exact (hdisj j _ hh.symm).elim
      | succ i =>
        induction l using Fin.cases with
        | zero => exact (hdisj i _ hh).elim
        | succ j => exact congrArg Fin.succ (hix hh)
    obtain ⟨N,hwn,hbn,hen⟩ := hwrite v k _ (hvalue d (assemble k v))
    have hz0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hz1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hnc : ∃ x y, N.eval x ≠ N.eval y := by
      refine ⟨Fin.cons 0 (fun _ => 0), Fin.cons 0 (fun _ => 1), ?_⟩
      intro hh
      rw [hen 0 (fun _ => 0) le_rfl (fun _ => hz0), hen 0 (fun _ => 1) le_rfl (fun _ => hz1)] at hh
      have hh' : (0 : ℝ) = 1 := congrFun hh first.succ
      norm_num at hh'
    apply lift (Sum.inr (v,d,some k)) (r+1) (by omega) e he N hnc (by omega) hbn
    intro w hw
    have hwi : w ∘ e = Fin.cons (w (reg o)) (w ∘ ix) := by
      funext i
      induction i using Fin.cases <;> rfl
    have hEval := hen _ (w ∘ ix) (hw.2.1 (parity v,d)).1 hw.1
    change N.eval (Fin.cons (w (reg o)) (w ∘ ix)) = _ at hEval
    rw [hwi, hEval]
    refine ⟨?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact Function.update_self _ _ _
      | succ i => exact hUpdX _ _ _
    · intro l hl
      exact Function.update_of_ne (fun hh => hl ⟨0, hh.symm⟩) _ _
  have hex (i : Fin m) : ∃ F : VectorReLUNet s s 2, F.width ≤ W ∧
      F.layerSSNP 0 ≤ c i ∧ F.layerSSNP 1 ≤ 1 ∧ F.layerSSNP 2 ≤ c i ∧
      ∀ w, Good w → F.eval w = update (schedule.get i) w := by
    dsimp only [c]
    cases schedule.get i with
    | inl p => exact liftGeo p.1 p.2
    | inr p =>
      obtain ⟨v,d,o⟩ := p
      cases o with
      | none => exact liftReset v d
      | some k => exact liftWrite v d k
  choose F hF using hex
  obtain ⟨net, hnetW, hnetG, hnetEval, _⟩ := hchain r s qOut W A Z
    (by omega) hAf (by omega) hZf F (fun i => ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1, (hF i).2.2.2.1⟩)
  refine ⟨net, hnetW, hnetG, ?_⟩
  intro x
  let z : Fin r → ℝ := fun q => (x q : ℝ)
  let init := A.eval z
  let run (l : List Step) (w : Fin s → ℝ) := l.foldl (fun w a => update a w) w
  have hInitX (i : Fin r) : init (ix i) = z i := hAx _ _
  have hInitY (o : Outputs) : init (reg o) = 0 :=
    hA0 _ _ (fun ⟨i, hi⟩ => hdisj i _ hi)
  have hInit : Good init := by
    refine ⟨fun i => ?_, fun p => ?_, fun p => ?_⟩
    · rw [hInitX]; exact (x i).property
    · rw [hInitY]; exact ⟨le_rfl, hE.le⟩
    · rw [hInitY]; exact ⟨le_rfl, (hB _).le⟩
  have hRunGood (l : List Step) (w : Fin s → ℝ) (hw : Good w) : Good (run l w) := by
    induction l generalizing w with
    | nil => exact hw
    | cons a l ih => exact ih _ (hGoodUpd a w hw)
  have hRunX (l : List Step) (w : Fin s → ℝ) (i : Fin r) : run l w (ix i) = w (ix i) := by
    induction l generalizing w with
    | nil => rfl
    | cons a l ih => exact (ih _).trans (hUpdX a w i)
  have hRunKeep (o : Outputs) (l : List Step) (w : Fin s → ℝ)
      (hk : ∀ a ∈ l, next a (w ∘ ix) (w (reg o)) = w (reg o) ∨ o ≠ target a) :
      run l w (reg o) = w (reg o) := by
    induction l generalizing w with
    | nil => rfl
    | cons a l ih =>
      have he : update a w (reg o) = w (reg o) := by
        rw [hUpdY]
        rcases hk a (by simp) with ha | ha
        · rw [ha]
          split <;> rfl
        · rw [if_neg ha]
      have hx : update a w ∘ ix = w ∘ ix := funext (hUpdX a w)
      exact (ih (update a w) (fun a' ha' => by rw [he, hx]; exact hk a' (by simp [ha']))).trans he
  have hFold (l : List (Fin m)) (w : Fin s → ℝ) (hw : Good w) :
      l.foldl (fun w i => (F i).eval w) w = run (l.map schedule.get) w := by
    induction l generalizing w with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, (hF i).2.2.2.2 w hw]
      exact ih _ (hGoodUpd _ _ hw)
  have hEval (o : Outputs) : net.eval z (outputIndex o) = run schedule init (reg o) := by
    rw [hnetEval, hFold _ _ hInit, hmapSchedule, hZ]
  have hEnd : Good (run schedule init) := hRunGood _ _ hInit
  change (∀ tau : Parity, net.eval z (outputIndex (Sum.inl (tau,0))) ∈ Set.Icc (0 : ℝ) E ∧
      net.eval z (outputIndex (Sum.inl (tau,1))) ∈ Set.Icc (0 : ℝ) E) ∧
    (∀ j : J, ∀ d : Fin 2, net.eval z (outputIndex (Sum.inr (j,d))) ∈ Set.Icc (0 : ℝ) (B j)) ∧ _
  refine ⟨fun tau => ?_, fun j d => ?_, ?_⟩
  · rw [hEval, hEval]
    exact ⟨hEnd.2.1 (tau,0), hEnd.2.1 (tau,1)⟩
  · rw [hEval]
    exact hEnd.2.2 (j,d)
  have hRunSum {I : Type} (l : List I) (embed : I → Step) (o : Outputs) (f : I → ℝ)
      (hn : l.Nodup) (hf : ∀ i, 0 ≤ f i)
      (hd : ∀ i i', 0 < f i → 0 < f i' → i = i')
      (hstep : ∀ i w, w ∘ ix = z → 0 ≤ w (reg o) →
        update (embed i) w (reg o) = max (w (reg o)) (f i))
      (w : Fin s → ℝ) (hx : w ∘ ix = z) (hw : 0 ≤ w (reg o)) :
      run (l.map embed) w (reg o) = max (w (reg o)) (l.map f).sum := by
    induction l generalizing w with
    | nil => exact (max_eq_left hw).symm
    | cons i l ih =>
      have he := hstep i w hx hw
      have hz : update (embed i) w ∘ ix = z := (funext (hUpdX _ _)).trans hx
      have hp' : 0 ≤ update (embed i) w (reg o) := he ▸ (hw.trans (le_max_left _ _))
      change run (l.map embed) (update (embed i) w) (reg o) = max (w (reg o)) (f i + (l.map f).sum)
      rw [ih (List.nodup_cons.mp hn).2 _ hz hp', he, max_assoc]
      congr 1
      by_cases hi : 0 < f i
      · have hzeroTail : ∀ j ∈ l, f j = 0 := by
          intro j hj
          apply le_antisymm _ (hf j)
          exact le_of_not_gt (fun hj' => (List.nodup_cons.mp hn).1 ((hd i j hi hj').symm ▸ hj))
        have hsum : (l.map f).sum = 0 := by
          rw [← List.sum_toFinset _ (List.nodup_cons.mp hn).2]
          exact Finset.sum_eq_zero fun j hj => hzeroTail j (List.mem_toFinset.mp hj)
        rw [hsum, add_zero, max_eq_left (hf i)]
      · have hzeroI : f i = 0 := le_antisymm (le_of_not_gt hi) (hf i)
        have hsum : 0 ≤ (l.map f).sum := by
          rw [← List.sum_toFinset _ (List.nodup_cons.mp hn).2]
          exact Finset.sum_nonneg fun j _ => hf j
        rw [hzeroI, zero_add, max_eq_right hsum]
  let lGeo := geo.map (Sum.inl : Geo → Step)
  let lRow (v : Aouter) := rowOps.map (fun a => (Sum.inr (v,a) : Step))
  have hGeoFinal (j : J) (d : Fin 2) : run schedule init (reg (Sum.inr (j,d))) = B j * G x j d := by
    let o : Outputs := Sum.inr (j,d)
    let f (a : Geo) := if o = target (Sum.inl a) then B a.1 * T (outer a.1) a.2 (z (outer a.1)) else 0
    have hf (a : Geo) : 0 ≤ f a := by
      dsimp [f]
      split
      · exact mul_nonneg (hB _).le (hT _ _ _).1
      · exact le_rfl
    have hd (a a' : Geo) (ha : 0 < f a) (ha' : 0 < f a') : a = a' := by
      obtain ⟨i,k⟩ := a
      obtain ⟨i',k'⟩ := a'
      have hif : o = Sum.inr (i,par k) := by
        by_contra hne
        change 0 < (if o = Sum.inr (i, par k) then _ else _) at ha
        rw [if_neg hne] at ha
        exact (lt_irrefl _ ha)
      have hif' : o = Sum.inr (i',par k') := by
        by_contra hne
        change 0 < (if o = Sum.inr (i', par k') then _ else _) at ha'
        rw [if_neg hne] at ha'
        exact (lt_irrefl _ ha')
      have he : i = i' := congrArg Prod.fst (Sum.inr.inj (hif.symm.trans hif'))
      subst i'
      have ht : 0 < T (outer i) k (z (outer i)) := by
        change 0 < (if o = Sum.inr (i, par k) then _ else _) at ha
        rw [if_pos hif] at ha
        exact (mul_pos_iff_of_pos_left (hB i)).mp ha
      have ht' : 0 < T (outer i) k' (z (outer i)) := by
        change 0 < (if o = Sum.inr (i, par k') then _ else _) at ha'
        rw [if_pos hif'] at ha'
        exact (mul_pos_iff_of_pos_left (hB i)).mp ha'
      rw [hunique _ _ _ _ ht ht']
    have hstep (a : Geo) (w : Fin s → ℝ) (hx : w ∘ ix = z) (hw : 0 ≤ w (reg o)) :
        update (Sum.inl a) w (reg o) = max (w (reg o)) (f a) := by
      rw [hUpdY, hx]
      change (if o = target (Sum.inl a) then max (w (reg o)) _ else _) = _
      by_cases he : o = target (Sum.inl a)
      · rw [if_pos he, show f a = _ from if_pos he]
      · rw [if_neg he, show f a = 0 from if_neg he, max_eq_left hw]
    have hsum : (geo.map f).sum = B j * G x j d := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
      have hfin : geo.toFinset = Finset.univ := by ext a; simp [geo, Finset.mem_toList]
      rw [hfin, Fintype.sum_sigma]
      rw [Finset.sum_eq_single j]
      · change (∑ k : Fin (K (outer j)), if o = Sum.inr (j,par k) then B j * T (outer j) k (z (outer j)) else 0) = _
        rw [show B j * G x j d = ∑ k : Fin (K (outer j)), B j * (if par k = d then T (outer j) k (z (outer j)) else 0) from Finset.mul_sum _ _ _]
        apply Finset.sum_congr rfl
        intro k _
        by_cases he : par k = d
        · subst d
          rw [if_pos rfl, if_pos rfl]
        · have ho : o ≠ Sum.inr (j,par k) := fun hh => he (congrArg Prod.snd (Sum.inr.inj hh)).symm
          rw [if_neg ho, if_neg he, mul_zero]
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        exact if_neg (fun hh => hi (congrArg Prod.fst (Sum.inr.inj hh)).symm)
      · simp
    have hmid := hRunSum geo Sum.inl o f (Finset.nodup_toList _) hf hd hstep init (funext hInitX) (hGood0 _ hInit _)
    change run lGeo init (reg o) = _ at hmid
    rw [hInitY, max_eq_right (by rw [← List.sum_toFinset _ (Finset.nodup_toList _)]; exact Finset.sum_nonneg fun a _ => hf a), hsum] at hmid
    change run (lGeo ++ rows.flatMap lRow) init (reg o) = _
    have hs' : run (lGeo ++ rows.flatMap lRow) init = run (rows.flatMap lRow) (run lGeo init) := List.foldl_append
    rw [hs']
    calc
      _ = run lGeo init (reg o) := hRunKeep o _ _ (by
        intro a ha
        obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp ha
        obtain ⟨act,_,rfl⟩ := List.mem_map.mp hv
        right
        exact Sum.inr_ne_inl)
      _ = _ := hmid
  let signCoeff (v : Aouter) (d : Fin 2) :=
    ∑ k : Fin (K first), value d (assemble k v) * T first k (z first)
  let lSign (v : Aouter) (d : Fin 2) := (ops d).map (fun a => (Sum.inr (v,a) : Step))
  have hSign (v : Aouter) (d : Fin 2) (hv : active x v) (w : Fin s → ℝ) (hw : Good w)
      (hx : w ∘ ix = z) : run (lSign v d) w (reg (Sum.inl (parity v,d))) = signCoeff v d := by
    let o : Outputs := Sum.inl (parity v,d)
    let a : Step := Sum.inr (v,d,none)
    let emb (k : Fin (K first)) : Step := Sum.inr (v,d,some k)
    let f (k : Fin (K first)) := value d (assemble k v) * T first k (z first)
    have hM : mask v z = 0 := hMaskClear x v hv
    have h0 : update a w (reg o) = 0 := by
      have he : o = target a := rfl
      rw [hUpdY, hx, if_pos he]
      change min (w (reg o)) (mask v z) = 0
      rw [hM, min_eq_right (hw.2.1 (parity v,d)).1]
    have hf (k : Fin (K first)) : 0 ≤ f k := mul_nonneg (hvalue d (assemble k v)).1 (hT _ _ _).1
    have hpos (k : Fin (K first)) (hk : 0 < f k) : 0 < T first k (z first) := by
      by_contra hn
      have hzero' := hzero first k (z first) hn
      change 0 < value d (assemble k v) * T first k (z first) at hk
      rw [hzero', mul_zero] at hk
      exact (lt_irrefl _ hk)
    have hstep (k : Fin (K first)) (y : Fin s → ℝ) (hy : y ∘ ix = z) (_ : 0 ≤ y (reg o)) :
        update (emb k) y (reg o) = max (y (reg o)) (f k) := by
      have he : o = target (emb k) := rfl
      rw [hUpdY, hy, if_pos he]
      change max (y (reg o)) (f k - mask v z) = _
      rw [hM, sub_zero]
    have hlist : lSign v d = a :: cells.map emb := by
      simp only [lSign, ops, List.map_cons, List.map_map, Function.comp_apply, a, emb]
      rfl
    rw [hlist]
    change run (cells.map emb) (update a w) (reg o) = _
    have hh := hRunSum cells emb o f (Finset.nodup_toList _) hf
      (fun i j hi hj => hunique first i j (z first) (hpos i hi) (hpos j hj)) hstep
        (update a w) ((funext (hUpdX a w)).trans hx) (h0.symm ▸ le_rfl)
    rw [h0] at hh
    have hs' : (cells.map f).sum = signCoeff v d := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
      have he : cells.toFinset = Finset.univ := by ext k; simp [cells, Finset.mem_toList]
      rw [he]
    rw [hs', max_eq_right (Finset.sum_nonneg (fun k _ => hf k))] at hh
    exact hh
  have hRowSign (v : Aouter) (d : Fin 2) (hv : active x v) (w : Fin s → ℝ) (hw : Good w)
      (hx : w ∘ ix = z) : run (lRow v) w (reg (Sum.inl (parity v,d))) = signCoeff v d := by
    let o : Outputs := Sum.inl (parity v,d)
    have hrowList : lRow v = signs.flatMap (lSign v) := by
      change (signs.flatMap ops).map _ = _
      rw [List.map_flatMap]
    rw [hrowList]
    have hs' : ∀ (l : List (Fin 2)), l.Nodup → d ∈ l → ∀ y, Good y → y ∘ ix = z →
        run (l.flatMap (lSign v)) y (reg o) = signCoeff v d := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hn hm y hy hxy
        have hsplit : run ((a :: l).flatMap (lSign v)) y =
            run (l.flatMap (lSign v)) (run (lSign v a) y) := List.foldl_append
        rw [hsplit]
        by_cases ha : a = d
        · subst a
          have hh : run (l.flatMap (lSign v)) (run (lSign v d) y) (reg o) = run (lSign v d) y (reg o) := by
            apply hRunKeep
            intro st hst
            obtain ⟨d',hd',hmem⟩ := List.mem_flatMap.mp hst
            obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hmem
            have hp1 : p.1 = d' := by
              change p ∈ (d',none) :: cells.map (fun k => (d',some k)) at hp'
              rcases List.mem_cons.mp hp' with he | he
              · exact congrArg Prod.fst he
              · obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
                rfl
            right
            intro he
            have he' : d = d' := (congrArg Prod.snd (Sum.inl.inj he)).trans hp1
            exact (List.nodup_cons.mp hn).1 (he'.symm ▸ hd')
          rw [hh]
          exact hSign v d hv y hy hxy
        · exact ih (List.nodup_cons.mp hn).2 ((List.mem_cons.mp hm).resolve_left (Ne.symm ha)) _
            (hRunGood _ _ hy) ((funext (hRunX _ _)).trans hxy)
    exact hs' signs (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _)) w hw hx
  have hCoeffFinal (u : Aouter) (d : Fin 2) (hu : active x u) :
      run schedule init (reg (Sum.inl (parity u,d))) = signCoeff u d := by
    let o : Outputs := Sum.inl (parity u,d)
    have htail : ∀ (l : List Aouter), l.Nodup → l.Pairwise (fun v v' => key v ≤ key v') →
        u ∈ l → ∀ w, Good w → w ∘ ix = z → run (l.flatMap lRow) w (reg o) = signCoeff u d := by
      intro l
      induction l with
      | nil => simp
      | cons v l ih =>
        intro hn hsort hm w hw hx
        have hsplit : run ((v :: l).flatMap lRow) w =
            run (l.flatMap lRow) (run (lRow v) w) := List.foldl_append
        rw [hsplit]
        have hsort' := List.pairwise_cons.mp hsort
        have hn' := List.nodup_cons.mp hn
        by_cases hv : v = u
        · subst v
          let y := run (lRow u) w
          have hy : Good y := hRunGood _ _ hw
          have hxy : y ∘ ix = z := (funext (hRunX _ _)).trans hx
          change run (l.flatMap lRow) y (reg o) = _
          have he : run (l.flatMap lRow) y (reg o) = y (reg o) := by
            apply hRunKeep
            intro a ha
            obtain ⟨v,hv,hmem⟩ := List.mem_flatMap.mp ha
            obtain ⟨⟨d',k⟩,_,rfl⟩ := List.mem_map.mp hmem
            by_cases htarget : o = target (Sum.inr (v,d',k))
            · left
              have hpar : parity u = parity v := congrArg Prod.fst (Sum.inl.inj htarget)
              have huv : u ≠ v := fun h => hn'.1 (h.symm ▸ hv)
              have hprot := hMaskProtect x u v hu hpar (hkey u v huv (hsort'.1 v hv))
              rw [hxy]
              cases k with
              | none =>
                change min (y (reg o)) (mask v z) = _
                exact min_eq_left ((hy.2.1 (parity u,d)).2.trans hprot)
              | some k =>
                change max (y (reg o)) (value d' (assemble k v) * T first k (z first) - mask v z) = _
                have hmul : value d' (assemble k v) * T first k (z first) ≤ E := by
                  have hval := hvalue d' (assemble k v)
                  calc
                    _ ≤ value d' (assemble k v) * 1 := mul_le_mul_of_nonneg_left (hT _ _ _).2 hval.1
                    _ = value d' (assemble k v) := mul_one _
                    _ ≤ E := hval.2
                exact max_eq_left ((sub_nonpos.mpr (hmul.trans hprot)).trans (hy.2.1 (parity u,d)).1)
            · exact Or.inr htarget
          rw [he]
          exact hRowSign u d hu w hw hx
        · exact ih hn'.2 hsort'.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hv)) _
            (hRunGood _ _ hw) ((funext (hRunX _ _)).trans hx)
    change run (lGeo ++ rows.flatMap lRow) init (reg o) = _
    have hsplit : run (lGeo ++ rows.flatMap lRow) init = run (rows.flatMap lRow) (run lGeo init) :=
      List.foldl_append
    rw [hsplit]
    exact htail rows hrowsNodup hrowsSorted (hrowsMem u) _ (hRunGood _ _ hInit)
      ((funext (hRunX _ _)).trans (funext hInitX))
  let C (tau : Parity) := net.eval z (outputIndex (Sum.inl (tau,0))) -
    net.eval z (outputIndex (Sum.inl (tau,1)))
  have hC (v : Aouter) (hv : active x v) : C (parity v) = coeff b x v := by
    change net.eval z (outputIndex (Sum.inl (parity v,0))) -
      net.eval z (outputIndex (Sum.inl (parity v,1))) = _
    rw [hEval, hEval, hCoeffFinal v 0 hv, hCoeffFinal v 1 hv]
    dsimp only [signCoeff, coeff]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← sub_mul]
    congr 1
    change max 0 (if (0 : Fin 2) = 0 then b (assemble k v) else -b (assemble k v)) -
      max 0 (if (1 : Fin 2) = 0 then b (assemble k v) else -b (assemble k v)) = b (assemble k v)
    rw [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rcases le_total 0 (b (assemble k v)) with hb' | hb'
    · rw [max_eq_right hb', max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left hb', max_eq_right (by linarith), zero_sub, neg_neg]
  have hY (j : J) (d : Fin 2) : net.eval z (outputIndex (Sum.inr (j,d))) / B j = G x j d := by
    rw [hEval, hGeoFinal]
    field_simp [(hB j).ne']
  change (∑ a : (q : Fin r) → Fin (K q), b a * ∏ q, T q (a q) (x q : ℝ)) =
    ∑ tau : Parity, C tau * ∏ j : J, (net.eval z (outputIndex (Sum.inr (j,tau j))) / B j)
  simp only [hY]
  exact terminal b x C hC
  /- @proof-region region.target-node.session.7ed5e54b900c4a57 end -/

end

end Statlib.Imported
