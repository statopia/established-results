import SerialUpdate
import Product

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Net

/-! ## Moving the full split norm product to the final layer -/

/-- Rescale a network so that every hidden layer factor is at most one and the final
affine layer carries the full split norm product.  The represented function is unchanged.
This version works for an arbitrary output dimension. -/
noncomputable def hiddenBalanced {n m : ℕ} (net : Net n m) : Net n m :=
  balanceAux net {Finset.univ} (singleton_univ_nonempty n)
    1 (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) 1

lemma evalVec_hiddenBalanced {n m : ℕ} (net : Net n m)
    (hpos : 0 < ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) :
    evalVec (hiddenBalanced net) = evalVec net := by
  funext x
  have h := evalVec_balanceAux net {Finset.univ} (singleton_univ_nonempty n)
    1 (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) 1
    (by norm_num) hpos (by norm_num) hpos x
  have hx : (1 : ℝ) • x = x := one_smul ℝ x
  rw [hx] at h
  have hprod : balProd net 1 (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) =
      ssnppAux net {Finset.univ} (singleton_univ_nonempty n) := by
    cases net <;> simp [balProd]
  rw [hprod] at h
  rw [one_mul] at h
  have hdiv : ssnppAux net {Finset.univ} (singleton_univ_nonempty n) /
      ssnppAux net {Finset.univ} (singleton_univ_nonempty n) = 1 :=
    div_self (ne_of_gt hpos)
  rw [hdiv, one_smul] at h
  simpa [hiddenBalanced] using h

lemma ssnppAux_hiddenBalanced {n m : ℕ} (net : Net n m)
    (hpos : 0 < ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) :
    ssnppAux (hiddenBalanced net) {Finset.univ} (singleton_univ_nonempty n) =
      ssnppAux net {Finset.univ} (singleton_univ_nonempty n) := by
  have h := ssnppAux_balanceAux net {Finset.univ} (singleton_univ_nonempty n)
    1 (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) 1
    (by norm_num) hpos (by norm_num) hpos
  have hprod : balProd net 1 (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) =
      ssnppAux net {Finset.univ} (singleton_univ_nonempty n) := by
    cases net <;> simp [balProd]
  rw [hprod] at h
  exact h

lemma balancedTail_hiddenBalanced {n m : ℕ} (net : Net n m)
    (hpos : 0 < ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) :
    BalancedTail (hiddenBalanced net) {Finset.univ}
      (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) :=
  balanceAux_balancedTail net {Finset.univ} (singleton_univ_nonempty n)
    (ssnppAux net {Finset.univ} (singleton_univ_nonempty n)) 1 hpos (by norm_num) hpos

end Net

namespace ActNet

lemma fineBound_embedAfterFirst_one (P : ℕ) :
    {n m : ℕ} → (net : Net n m) →
      ∀ {prevS : Finset (Finset (Fin n))}
        {prevE : Finset (Finset (Fin (P + n)))} {last : ℝ},
      Net.BalancedTail net prevS last →
      (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
      FineBound (Net.embedAfterFirst P net) prevE 1 :=
  Net.rec
    (motive := fun n m net => ∀
      {prevS : Finset (Finset (Fin n))}
      {prevE : Finset (Finset (Fin (P + n)))} {last : ℝ},
      Net.BalancedTail net prevS last →
      (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
      FineBound (Net.embedAfterFirst P net) prevE 1)
    (fun {n m : ℕ} (L : Layer m n) => by
      intro prevS prevE last hTail htail
      cases hTail with
      | affine _ _ _ _ =>
          simpa [Net.embedAfterFirst] using FineBound.id (P + n) prevE)
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ∀ {prevS : Finset (Finset (Fin m))}
          {prevE : Finset (Finset (Fin (P + m)))} {last : ℝ},
          Net.BalancedTail rest prevS last →
          (∀ T ∈ prevE, finTailSet P m T ∈ prevS) →
          FineBound (Net.embedAfterFirst P rest) prevE 1) =>
      by
      intro prevS prevE last hTail htail
      cases hTail with
      | relu L0 rest0 prev last0 hL hTailRest =>
          have hBound : Layer.BoundOn (Layer.embedNext P n m L).W
              (Layer.embedNext P n m L).b prevE 1 :=
            Layer.boundOn_embedNext_tail_one (p := P) L htail hL
          have htail' : ∀ S ∈ admissibleSets (Layer.embedNext P n m L).W
              (Layer.embedNext P n m L).b,
              finTailSet P m S ∈ admissibleSets L.W L.b := by
            intro S hS
            have hSad : Admissible (Layer.embedNext P n m L).W
                (Layer.embedNext P n m L).b S := by
              simpa [admissibleSets] using hS
            simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Layer.embedNext_admissible_tail L hSad
          have hrec := ih hTailRest htail'
          simpa [Net.embedAfterFirst, mul_one] using
            (FineBound.relu (Layer.embedNext P n m L)
              (Net.embedAfterFirst P rest) prevE 1 1 (by norm_num) (by norm_num)
              hBound hrec))

end ActNet

namespace ActNet

/-- A chain of state-preserving scalar updates. -/
noncomputable def serialUpdates (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ) :
    List (Net d 1 × ℝ) → ActNet (q + d) (q + d)
  | [] => .id (q + d)
  | (net, a) :: rest =>
      ActNet.comp (serialUpdateAct q d acc a Γ net)
        (serialUpdates q d acc Γ rest)

private lemma evalVec_serialUpdates_aux (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ) :
    ∀ (terms : List (Net d 1 × ℝ)) (state : Fin (q + d) → ℝ),
      acc.val < q →
      (∀ i, 0 ≤ state i) →
      0 < Γ →
      (∀ net a, (net, a) ∈ terms →
        match net with
        | .affine _ => True
        | .relu _ _ => 0 < Net.ssnpp net) →
      (∀ net a, (net, a) ∈ terms → 0 ≤ a) →
      (∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
        0 ≤ state acc + (pref.map
          (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart q d state) 0)).sum) →
      evalVec (serialUpdates q d acc Γ terms) state =
        Function.update state acc
          (state acc + (terms.map
            (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart q d state) 0)).sum) := by
  intro terms
  induction terms with
  | nil =>
      simp [serialUpdates]
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      intro state hacc hstate hΓ hpos ha hpart
      have htail : ∀ i, 0 ≤ Layer.tailPart q d state i :=
        fun i => hstate (Fin.natAdd q i)
      have hsingle : 0 ≤ state acc + a * Net.evalVec net (Layer.tailPart q d state) 0 := by
        simpa using hpart [(net, a)] rest (by simp)
      have hupd : evalVec (serialUpdateAct q d acc a Γ net) state =
          Function.update state acc
            (state acc + a * Net.evalVec net (Layer.tailPart q d state) 0) := by
        cases net with
        | affine L =>
            exact serialUpdateAct_eval_affine q d acc a Γ L state hstate hsingle
        | relu L restNet =>
            exact serialUpdateAct_eval_relu q d _ acc a Γ L restNet state
              (ha (Net.relu L restNet) a (by simp))
              hΓ (hpos (Net.relu L restNet) a (by simp)) hstate hsingle
      let y := Function.update state acc
        (state acc + a * Net.evalVec net (Layer.tailPart q d state) 0)
      have hy_nonneg : ∀ i, 0 ≤ y i := by
        intro i
        by_cases hi : i = acc
        · subst i
          simpa [y, Function.update] using hsingle
        · simp [y, Function.update, hi, hstate i]
      have hytail : Layer.tailPart q d y = Layer.tailPart q d state := by
        funext i
        have hne : Fin.natAdd q i ≠ acc := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.natAdd] at hv
          omega
        simp [y, Layer.tailPart, Function.update_of_ne hne]
      have hposTail : ∀ net' a', (net', a') ∈ rest →
          match net' with
          | .affine _ => True
          | .relu _ _ => 0 < Net.ssnpp net' := by
        intro net' a' hmem
        exact hpos net' a' (by simp [hmem])
      have haTail : ∀ net' a', (net', a') ∈ rest → 0 ≤ a' := by
        intro net' a' hmem
        exact ha net' a' (by simp [hmem])
      have hpartTail : ∀ (pref tail : List (Net d 1 × ℝ)), pref ++ tail = rest →
          0 ≤ y acc + (pref.map
            (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart q d y) 0)).sum := by
        intro pref tail heq
        rw [hytail]
        have hjoin := hpart ((net, a) :: pref) tail (by simp [heq])
        simp only [List.map_cons, List.sum_cons] at hjoin
        simpa [y, Function.update, add_assoc] using hjoin
      have hrec := ih y hacc hy_nonneg hΓ hposTail haTail hpartTail
      rw [serialUpdates]
      simp only [ActNet.evalVec_comp, hupd]
      rw [hrec]
      rw [hytail]
      funext i
      by_cases hi : i = acc
      · subst i
        simp [y, Function.update, List.map_cons, List.sum_cons, add_assoc]
      · simp [y, Function.update, hi, List.map_cons]

lemma evalVec_serialUpdates (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ)
    (terms : List (Net d 1 × ℝ)) (state : Fin (q + d) → ℝ)
    (hacc : acc.val < q) (hstate : ∀ i, 0 ≤ state i) (hΓ : 0 < Γ)
    (hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net)
    (ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a)
    (hpart : ∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
      0 ≤ state acc + (pref.map
        (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart q d state) 0)).sum) :
    evalVec (serialUpdates q d acc Γ terms) state =
      Function.update state acc
        (state acc + (terms.map
          (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart q d state) 0)).sum) :=
  evalVec_serialUpdates_aux q d acc Γ terms state hacc hstate hΓ hpos ha hpart

lemma fineBound_serialIdAct (q d : ℕ) (acc : Fin (q + d)) :
    FineBound (serialIdAct q d acc) {Finset.univ} 1 := by
  rw [serialIdAct, mergeTailAcc_zero_eq_id]
  simpa [ActNet.start, mul_one] using
    (FineBound.relu (Layer.id (q + d)) (ActNet.id (q + d))
      {Finset.univ} 1 1 (by norm_num) (by norm_num)
      (Layer.boundOn_of_bound (Layer.fullBound_to_bound (Layer.fullBound_id _) _) _)
      (FineBound.id (q + d) _))

lemma serialUpdateAct_fineBound_le (q d : ℕ) (acc : Fin (q + d))
    (a Γ : ℝ) (net : Net d 1) (ha0 : 0 ≤ a) (hΓ : 0 < Γ)
    (hpos : match net with
      | .affine _ => True
      | .relu _ _ => 0 < Net.ssnpp net)
    (hss : Net.ssnpp net ≤ Γ) :
    FineBound (serialUpdateAct q d acc a Γ net) {Finset.univ} (1 + a * Γ) := by
  by_cases haZ : a = 0
  · subst a
    have hser : serialUpdateAct q d acc 0 Γ net = serialIdAct q d acc := by
      cases net <;> simp [serialUpdateAct]
    rw [hser]
    simpa using fineBound_serialIdAct q d acc
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haZ)
    cases net with
    | affine L =>
        have hLfac : layerFactor L.W L.b {Finset.univ} (singleton_univ_nonempty d) ≤ Γ := by
          simpa [Net.ssnpp, Net.ssnppAux] using hss
        have hLbound : Layer.BoundOn L.W L.b {Finset.univ} Γ := by
          intro S T hS hT
          exact (Layer.boundOn_layerFactor L.W L.b {Finset.univ}
            (singleton_univ_nonempty d) S T hS hT).trans hLfac
        have hres : Layer.BoundOn (L.scale a).W (L.scale a).b {Finset.univ} (a * Γ) := by
          simpa [Layer.scale, Layer.scale_eq_rescale] using
            Layer.boundOn_rescale a a hapos hapos L.W L.b {Finset.univ} hLbound
        have hQ : Admissible (L.scale a).W (L.scale a).b Finset.univ := by
          intro i _ j _ hij
          exact False.elim (hij (Subsingleton.elim i j))
        have hfullL : Layer.FullBound (L.scale a).W (a * Γ) := by
          have h := Layer.fullBound_rowMask_of_boundOn_univ
            (Q := (Finset.univ : Finset (Fin 1))) hQ hres
          simpa only [Layer.rowMask_univ] using h
        have hfullMerge : Layer.FullBound
            (Layer.mergeTailAcc q d acc (L.scale a)).W (1 + a * Γ) :=
          Layer.fullBound_mergeTailAcc acc (L.scale a) hfullL
        have hboundMerge : Layer.BoundOn
            (Layer.mergeTailAcc q d acc (L.scale a)).W
            (Layer.mergeTailAcc q d acc (L.scale a)).b {Finset.univ} (1 + a * Γ) :=
          Layer.boundOn_of_bound (Layer.fullBound_to_bound hfullMerge _) _
        rw [serialUpdateAct_affine_eq q d acc a Γ L haZ]
        have hrel := FineBound.relu (Layer.mergeTailAcc q d acc (L.scale a))
          (ActNet.id (q + d)) {Finset.univ} (1 + a * Γ) 1
          (by positivity) (by norm_num) hboundMerge (FineBound.id (q + d) _)
        simpa [ActNet.start] using hrel
    | relu L rest =>
        let first : ℝ := Real.sqrt Γ
        let Lb : Layer _ d := Net.balancedReluFirst L rest first
        let restb : Net _ 1 := Net.balancedReluTail L rest first
        let last : ℝ := Net.ssnpp (Net.relu L rest) / first
        let L1 : Layer _ d := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
        let rest1 : Net _ 1 := Net.scaleUpdateTail restb a
        let hidden : ActNet (q + d) (q + d + Net.tailWidth rest1) :=
          ActNet.relu (Layer.embedFirst q d _ L1) (Net.embedAfterFirst (q + d) rest1)
        let merge : Layer (q + d) (q + d + Net.tailWidth rest1) :=
          Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1)
        have hser : serialUpdateAct q d acc a Γ (Net.relu L rest) =
            ActNet.append hidden merge := by
          simp only [serialUpdateAct, if_neg haZ]
          rfl
        have hfirst_pos : 0 < first := Real.sqrt_pos.mpr hΓ
        have hbal : Net.balance (Net.relu L rest) first = Net.relu Lb restb := by
          simpa [Lb, restb, first] using Net.balance_relu_eq L rest (Real.sqrt Γ)
        have hcertBal : Net.Balanced (Net.relu Lb restb) {Finset.univ} first
            (Net.ssnpp (Net.relu L rest) / first) := by
          rw [← hbal]
          exact Net.balance_relu_balanced L rest first hfirst_pos hpos
        have hscaleCert := Net.balanced_scaleUpdate (Net.relu Lb restb) {Finset.univ}
          first last a hapos hcertBal
        have hcert : Net.Balanced (Net.relu L1 rest1) {Finset.univ}
            (Real.sqrt a * first) (Real.sqrt a * last) := by
          simpa [Net.scaleUpdate, L1, rest1] using hscaleCert
        have hL1 : Layer.BoundOn L1.W L1.b {Finset.univ} (Real.sqrt a * first) := by
          cases hcert with
          | relu _ _ _ _ _ hL _ => exact hL
        have hTail : Net.BalancedTail rest1 (admissibleSets L1.W L1.b)
            (Real.sqrt a * last) := by
          cases hcert with
          | relu _ _ _ _ _ _ hT => exact hT
        have hfirst_nonneg : 0 ≤ Real.sqrt a * first :=
          mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg Γ)
        have hEmbedBound := Layer.boundOn_embedFirst_univ (q := q) (d := d) (w := _)
          (L := L1) hL1 hfirst_nonneg
        have hfirst_sq : (Real.sqrt a * first) ^ 2 = a * Γ := by
          simp only [first]
          rw [mul_pow, Real.sq_sqrt (le_of_lt hapos), Real.sq_sqrt (le_of_lt hΓ)]
        have hEmbedBound' : Layer.BoundOn (Layer.embedFirst q d _ L1).W
            (Layer.embedFirst q d _ L1).b {Finset.univ} (Real.sqrt (1 + a * Γ)) := by
          have hEq : Real.sqrt (1 + (Real.sqrt a * first) ^ 2) =
              Real.sqrt (1 + a * Γ) := by rw [hfirst_sq]
          rwa [hEq] at hEmbedBound
        have htailMap : ∀ T ∈ admissibleSets (Layer.embedFirst q d _ L1).W
            (Layer.embedFirst q d _ L1).b,
            finTailSet (q + d) _ T ∈ admissibleSets L1.W L1.b := by
          intro T hT
          have hAd : Admissible (Layer.embedFirst q d _ L1).W
              (Layer.embedFirst q d _ L1).b T := by
            simpa [admissibleSets] using hT
          simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Layer.embedFirst_admissible_tail L1 hAd
        have hTailFine : FineBound (Net.embedAfterFirst (q + d) rest1)
            (admissibleSets (Layer.embedFirst q d _ L1).W
              (Layer.embedFirst q d _ L1).b) 1 :=
          fineBound_embedAfterFirst_one (q + d) rest1 hTail htailMap
        have hHiddenFine : FineBound hidden {Finset.univ} (Real.sqrt (1 + a * Γ)) := by
          have h := FineBound.relu (Layer.embedFirst q d _ L1)
            (Net.embedAfterFirst (q + d) rest1) {Finset.univ}
            (Real.sqrt (1 + a * Γ)) 1 (Real.sqrt_nonneg _) (by norm_num)
            hEmbedBound' hTailFine
          simpa [hidden] using h
        have hFinal := Net.balancedTail_finalBound hTail
        have hmap := Net.tailPrev_embedAfterFirst_map (P := q + d) rest1 htailMap
        have hMergeBoundRaw := Layer.boundOn_mergeAcc_tail (p := q + d)
          (w := Net.tailWidth rest1) acc (Net.finalLayer rest1) hmap hFinal
        have hlast_nonneg : 0 ≤ Real.sqrt a * last := by
          exact mul_nonneg (Real.sqrt_nonneg a)
            (div_nonneg (Net.ssnppAux_nonneg _ _ _) (Real.sqrt_nonneg Γ))
        have hlast_le : Real.sqrt a * last ≤ Real.sqrt a * first := by
          have hdiv : Net.ssnpp (Net.relu L rest) / first ≤ first := by
            rw [div_le_iff₀ hfirst_pos]
            change Net.ssnpp (Net.relu L rest) ≤ first * first
            rw [show first = Real.sqrt Γ by rfl, Real.mul_self_sqrt (le_of_lt hΓ)]
            exact hss
          exact mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg a)
        have hlast_sq : (Real.sqrt a * last) ^ 2 ≤ a * Γ := by
          have hpow := pow_le_pow_left₀ hlast_nonneg hlast_le 2
          calc (Real.sqrt a * last) ^ 2 ≤ (Real.sqrt a * first) ^ 2 := hpow
            _ = a * Γ := hfirst_sq
        have hMergeBound : Layer.BoundOn merge.W merge.b
            (ActNet.tailPrev hidden {Finset.univ}) (Real.sqrt (1 + a * Γ)) := by
          intro S T hS hT
          exact (hMergeBoundRaw S T hS hT).trans (Real.sqrt_le_sqrt (by linarith))
        have hApp := ActNet.fineBound_append hidden merge hHiddenFine
          (Real.sqrt_nonneg (1 + a * Γ)) hMergeBound
        rw [hser]
        convert hApp using 1
        rw [Real.mul_self_sqrt (by positivity)]

lemma fineBound_serialUpdates (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ) :
    ∀ (terms : List (Net d 1 × ℝ)), 0 < Γ →
      (∀ net a, (net, a) ∈ terms →
        match net with
        | .affine _ => True
        | .relu _ _ => 0 < Net.ssnpp net) →
      (∀ net a, (net, a) ∈ terms → 0 ≤ a ∧ Net.ssnpp net ≤ Γ) →
      FineBound (serialUpdates q d acc Γ terms) {Finset.univ}
        (terms.map (fun p => 1 + p.2 * Γ)).prod := by
  intro terms
  induction terms with
  | nil => intro _ _ _; simpa using FineBound.id (q + d) {Finset.univ}
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      intro hΓ hpos ha
      have ha0 : 0 ≤ a := ha net a (by simp) |>.1
      have hss : Net.ssnpp net ≤ Γ := ha net a (by simp) |>.2
      have hupd : FineBound (serialUpdateAct q d acc a Γ net)
          {Finset.univ} (1 + a * Γ) :=
        serialUpdateAct_fineBound_le q d acc a Γ net ha0 hΓ
          (hpos net a (by simp)) hss
      have hposTail : ∀ net' a', (net', a') ∈ rest →
          match net' with
          | .affine _ => True
          | .relu _ _ => 0 < Net.ssnpp net' := by
        intro net' a' hmem; exact hpos net' a' (by simp [hmem])
      have haTail : ∀ net' a', (net', a') ∈ rest → 0 ≤ a' ∧ Net.ssnpp net' ≤ Γ := by
        intro net' a' hmem; exact ha net' a' (by simp [hmem])
      have hrec := ih hΓ hposTail haTail
      rw [serialUpdates]
      have hcomp := ActNet.comp_fineBound
        (serialUpdateAct q d acc a Γ net) (serialUpdates q d acc Γ rest)
        hupd hrec
      simpa [List.map_cons, List.prod_cons] using hcomp

lemma hiddenProd_serialUpdates_le (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ)
    (terms : List (Net d 1 × ℝ)) (hΓ : 0 < Γ)
    (hpos : ∀ net a, (net, a) ∈ terms →
      match net with
      | .affine _ => True
      | .relu _ _ => 0 < Net.ssnpp net)
    (ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a ∧ Net.ssnpp net ≤ Γ) :
    ActNet.hiddenProd (serialUpdates q d acc Γ terms) {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤
      (terms.map (fun p => 1 + p.2 * Γ)).prod :=
  ActNet.hiddenProd_le_fineBound _ _ _ (fineBound_serialUpdates q d acc Γ terms hΓ hpos ha)

end ActNet

end LipschitzNN
