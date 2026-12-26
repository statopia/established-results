import NetTools
import Product

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace SerialShift

noncomputable def initLayer (d : ℕ) (S₀ : ℝ) : Layer (1 + d) d where
  W := Matrix.of fun r j =>
    if r.val = 0 then 0 else if j.val = r.val - 1 then 1 else 0
  b := fun r => if r.val = 0 then S₀ else 0

noncomputable def readoutLayer (d : ℕ) (S₀ : ℝ) : Layer 1 (1 + d) where
  W := Matrix.of fun _ j => if j.val = 0 then 1 else 0
  b := fun _ => -S₀

lemma initLayer_apply_zero (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ) :
    (initLayer d S₀).apply x ⟨0, by omega⟩ = S₀ := by
  classical
  rw [Layer.apply]
  simp [initLayer, Matrix.mulVec, dotProduct]

lemma initLayer_apply_natAdd (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    (initLayer d S₀).apply x (Fin.natAdd 1 j) = x j := by
  classical
  rw [Layer.apply]
  simp only [initLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  have hval : (Fin.natAdd 1 j).val = j.val + 1 := by
    rw [Fin.val_natAdd]
    omega
  have hne : (Fin.natAdd 1 j).val ≠ 0 := by omega
  simp only [hne, if_false]
  rw [Finset.sum_eq_single j]
  · have hcond : j.val = (Fin.natAdd 1 j).val - 1 := by omega
    rw [if_pos hcond]
    simp
  · intro k _ hk
    have hkj : k.val ≠ j.val := fun h => hk (Fin.ext h)
    have hne' : k.val ≠ (Fin.natAdd 1 j).val - 1 := by omega
    rw [if_neg hne']
    simp
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

lemma initLayer_apply_zero_coord (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ)
    (i : Fin (1 + d)) (hi : i.val = 0) : (initLayer d S₀).apply x i = S₀ := by
  have hieq : i = (⟨0, by omega⟩ : Fin (1 + d)) := Fin.ext hi
  simpa [hieq] using initLayer_apply_zero d S₀ x

lemma initLayer_apply_nonzero (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ)
    (i : Fin (1 + d)) (hi : i.val ≠ 0) :
    (initLayer d S₀).apply x i = x ⟨i.val - 1, by omega⟩ := by
  classical
  rw [Layer.apply]
  simp only [initLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  simp only [hi, if_false]
  let j : Fin d := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single j]
  · have hsub : i.val - 1 = j.val := rfl
    simp [hsub]
  · intro k _ hk
    have hne' : k.val ≠ i.val - 1 := by
      intro hEq
      exact hk (Fin.ext hEq)
    simp [hne']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

lemma initLayer_range (d : ℕ) (S₀ : ℝ) {x : Fin d → ℝ} (hS₀ : 0 ≤ S₀)
    (hx : ∀ i, 0 ≤ x i) (i : Fin (1 + d)) :
    0 ≤ (initLayer d S₀).apply x i := by
  by_cases hi : i.val = 0
  · rw [initLayer_apply_zero_coord d S₀ x i hi]
    exact hS₀
  · rw [initLayer_apply_nonzero d S₀ x i hi]
    exact hx _

lemma initLayer_tail (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ) :
    Layer.tailPart 1 d ((initLayer d S₀).apply x) = x := by
  funext j
  exact initLayer_apply_natAdd d S₀ x j

lemma evalVec_start_initLayer (d : ℕ) (S₀ : ℝ) (x : Fin d → ℝ)
    (hS₀ : 0 ≤ S₀) (hx : ∀ i, 0 ≤ x i) :
    ActNet.evalVec (ActNet.start (initLayer d S₀)) x = (initLayer d S₀).apply x := by
  funext i
  simp only [ActNet.start, ActNet.evalVec_relu, reluVec, ActNet.evalVec_id,
    initLayer_range d S₀ hS₀ hx i, max_eq_left]

lemma initLayer_bound (d : ℕ) (S₀ : ℝ) : Layer.Bound (initLayer d S₀).W (initLayer d S₀).b 1 := by
  classical
  refine Layer.rowBound (initLayer d S₀).W (initLayer d S₀).b 1 (by norm_num) ?_ ?_
  · intro i j hij _hnot
    refine Finset.sum_eq_zero ?_
    intro k _
    simp only [initLayer, Matrix.of_apply]
    by_cases hi : i.val = 0
    · rw [if_pos hi]; ring
    · by_cases hj : j.val = 0
      · rw [if_pos hj]; ring
      · rw [if_neg hi, if_neg hj]
        by_cases hk : k.val = i.val - 1
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hjne : k.val ≠ j.val - 1 := by
            have hiLt := i.isLt
            have hjLt := j.isLt
            omega
          rw [if_pos hk, if_neg hjne]; ring
        · rw [if_neg hk]; ring
  · intro i
    simp only [initLayer, Matrix.of_apply]
    by_cases hi : i.val = 0
    · have hsum : (∑ k : Fin d,
          (if i.val = 0 then (0 : ℝ) else
            if k.val = i.val - 1 then 1 else 0) ^ 2) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k _
        rw [if_pos hi]
        simp
      rw [hsum]
      norm_num
    · have hiLt := i.isLt
      let j0 : Fin d := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · rw [if_neg hi]
        have hcond : j0.val = i.val - 1 := rfl
        rw [if_pos hcond]
      · intro k _ hk
        rw [if_neg hi]
        have hkne : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
        rw [if_neg hkne]
        norm_num
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j0))

lemma readoutLayer_apply (d : ℕ) (S₀ : ℝ) (z : Fin (1 + d) → ℝ) :
    (readoutLayer d S₀).apply z 0 = z 0 - S₀ := by
  classical
  rw [Layer.apply]
  simp only [readoutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  let j0 : Fin (1 + d) := 0
  rw [Finset.sum_eq_single j0]
  · simp [j0]; ring
  · intro j _ hj
    have hjval : j.val ≠ 0 := by
      intro h
      exact hj (Fin.ext h)
    simp [hjval]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j0))

lemma readoutLayer_bound (d : ℕ) (S₀ : ℝ) :
    Layer.Bound (readoutLayer d S₀).W (readoutLayer d S₀).b 1 := by
  classical
  refine Layer.rowBound (readoutLayer d S₀).W (readoutLayer d S₀).b 1 (by norm_num) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    simp only [readoutLayer, Matrix.of_apply]
    let j0 : Fin (1 + d) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hj
      have hjne : j.val ≠ 0 := by
        intro h
        exact hj (Fin.ext h)
      rw [if_neg hjne]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j0))

lemma start_initLayer_fineBound (d : ℕ) (S₀ : ℝ) :
    ActNet.FineBound (ActNet.start (initLayer d S₀)) {Finset.univ} 1 := by
  simpa [ActNet.start] using
    (ActNet.FineBound.relu (initLayer d S₀) (ActNet.id (1 + d))
      ({Finset.univ} : Finset (Finset (Fin d))) (1 : ℝ) (1 : ℝ)
      (by norm_num) (by norm_num)
      (Layer.boundOn_of_bound (initLayer_bound d S₀) _)
      (ActNet.FineBound.id (1 + d) _))

lemma readoutLayer_boundOn (d : ℕ) (S₀ : ℝ)
    (prev : Finset (Finset (Fin (1 + d)))) :
    Layer.BoundOn (readoutLayer d S₀).W (readoutLayer d S₀).b prev 1 :=
  Layer.boundOn_of_bound (readoutLayer_bound d S₀) prev

noncomputable def acc0 (d : ℕ) : Fin (1 + d) := ⟨0, by omega⟩

lemma acc0_val (d : ℕ) : (acc0 d).val = 0 := rfl

noncomputable def act {d : ℕ} (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ)) :
    ActNet d (1 + d) :=
  ActNet.comp (ActNet.start (initLayer d S₀))
    (ActNet.serialUpdates 1 d (acc0 d) Γ terms)

noncomputable def net {d : ℕ} (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ)) : Net d 1 :=
  ActNet.finish (act S₀ Γ terms) (readoutLayer d S₀)

lemma net_eval_of_prefix {d : ℕ} (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ))
    (x : E d) (hx0 : ∀ i, 0 ≤ x.ofLp i) (hΓ : 0 < Γ)
    (hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net)
    (ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a)
    (hpart : ∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
      0 ≤ S₀ + (pref.map (fun p =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum) :
    Net.eval (net S₀ Γ terms) x =
      (terms.map (fun p => p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum := by
  classical
  let xv : Fin d → ℝ := fun i => x.ofLp i
  let st := (initLayer d S₀).apply xv
  have hst_tail : Layer.tailPart 1 d st = xv := initLayer_tail d S₀ xv
  have hS₀ : 0 ≤ S₀ := by
    have h := hpart [] terms (by simp)
    simpa using h
  have hst0 : st (acc0 d) = S₀ := by
    simpa [st, acc0] using initLayer_apply_zero d S₀ xv
  have hpartSt : ∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
      0 ≤ st (acc0 d) + (pref.map
        (fun p => p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum := by
    intro pref rest heq
    rw [hst0, hst_tail]
    exact hpart pref rest heq
  have hser := ActNet.evalVec_serialUpdates 1 d (acc0 d) Γ terms st
    (by simp [acc0]) (fun i => initLayer_range d S₀ hS₀ hx0 i) hΓ hpos ha hpartSt
  have hupd : ActNet.evalVec (ActNet.serialUpdates 1 d (acc0 d) Γ terms) st =
      Function.update st (acc0 d)
        (st (acc0 d) + (terms.map (fun p =>
          p.2 * Net.evalVec p.1 xv 0)).sum) := by
    simpa [hst_tail] using hser
  rw [Net.eval, net, ActNet.evalVec_finish, act, ActNet.evalVec_comp,
    evalVec_start_initLayer d S₀ xv hS₀ hx0, hupd]
  rw [readoutLayer_apply]
  have hzero : (0 : Fin (1 + d)) = acc0 d := by
    apply Fin.ext
    simp [acc0]
  rw [hzero, Function.update_self, hst0]
  ring

lemma serialUpdates_depth_le (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ)
    (terms : List (Net d 1 × ℝ)) :
    ActNet.depth (ActNet.serialUpdates q d acc Γ terms) ≤
      (terms.map (fun p => p.1.depth + 1)).sum := by
  induction terms with
  | nil => simp [ActNet.serialUpdates, ActNet.depth]
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      simp only [ActNet.serialUpdates, ActNet.depth_comp, List.map_cons, List.sum_cons]
      have hu := serialUpdateAct_depth_le q d acc a Γ net
      omega

lemma net_depth_le (d : ℕ) (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ)) :
    (net (d := d) S₀ Γ terms).depth ≤
      1 + (terms.map (fun p => p.1.depth + 1)).sum := by
  have hfin : (net (d := d) S₀ Γ terms).depth = (act S₀ Γ terms).depth := by
    simp [net, ActNet.depth_finish]
  have hact : (act (d := d) S₀ Γ terms).depth =
      1 + ActNet.depth (ActNet.serialUpdates 1 d (acc0 d) Γ terms) := by
    simp [act, ActNet.depth_comp, ActNet.start, ActNet.depth]
  rw [hfin, hact]
  have h := serialUpdates_depth_le 1 d (acc0 d) Γ terms
  omega

lemma serialUpdates_width_le (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ) (Q : ℕ)
    (terms : List (Net d 1 × ℝ)) (hbase : q + d ≤ Q)
    (hterms : ∀ net a, (net, a) ∈ terms → q + d + net.width ≤ Q) :
    ActNet.width (ActNet.serialUpdates q d acc Γ terms) ≤ Q := by
  induction terms with
  | nil => simpa [ActNet.serialUpdates, ActNet.width] using hbase
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      have htail : ∀ net' a', (net', a') ∈ rest → q + d + net'.width ≤ Q := by
        intro net' a' hmem
        exact hterms net' a' (by simp [hmem])
      have hrec := ih htail
      have hupd := serialUpdateAct_width_le q d acc a Γ net
      have hterm := hterms net a (by simp)
      rw [ActNet.serialUpdates]
      apply le_trans (ActNet.width_comp _ _)
      exact max_le (by omega) hrec

lemma net_width_le (d : ℕ) (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ)) (Q : ℕ)
    (hbase : 1 + d ≤ Q)
    (hterms : ∀ net a, (net, a) ∈ terms → 1 + d + net.width ≤ Q) :
    (net (d := d) S₀ Γ terms).width ≤ Q := by
  have hfin : (net (d := d) S₀ Γ terms).width =
      max (ActNet.width (act S₀ Γ terms)) 1 := by
    simp [net, ActNet.width_finish]
  have hact : ActNet.width (act (d := d) S₀ Γ terms) ≤ Q := by
    unfold act
    apply le_trans (ActNet.width_comp _ _)
    refine max_le ?_ ?_
    · simp [ActNet.start, ActNet.width]
      omega
    · exact serialUpdates_width_le 1 d (acc0 d) Γ Q terms (by omega) hterms
  rw [hfin]
  exact max_le hact (by omega)

lemma act_fineBound (d : ℕ) (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ))
    (hΓ : 0 < Γ)
    (hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net)
    (ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a ∧ Net.ssnpp net ≤ Γ) :
    ActNet.FineBound (act S₀ Γ terms) {Finset.univ}
      (terms.map (fun p => 1 + p.2 * Γ)).prod := by
  have hinit := start_initLayer_fineBound d S₀
  have hser := ActNet.fineBound_serialUpdates 1 d (acc0 d) Γ terms hΓ hpos ha
  have hcomp := ActNet.comp_fineBound (ActNet.start (initLayer d S₀))
    (ActNet.serialUpdates 1 d (acc0 d) Γ terms) hinit hser
  simpa [act] using hcomp

lemma net_ssnpp_le (d : ℕ) (S₀ Γ : ℝ) (terms : List (Net d 1 × ℝ))
    (hΓ : 0 < Γ)
    (hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net)
    (ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a ∧ Net.ssnpp net ≤ Γ) :
    Net.ssnpp (net S₀ Γ terms) ≤ (terms.map (fun p => 1 + p.2 * Γ)).prod := by
  have hfb := act_fineBound d S₀ Γ terms hΓ hpos ha
  have hss := ActNet.ssnppAux_finish_le_fineBound
    (act (d := d) S₀ Γ terms) (readoutLayer d S₀) {Finset.univ}
    (singleton_univ_nonempty d) hfb (readoutLayer_boundOn d S₀ _)
  simpa [Net.ssnpp, net, mul_one] using hss

end SerialShift

end LipschitzNN
