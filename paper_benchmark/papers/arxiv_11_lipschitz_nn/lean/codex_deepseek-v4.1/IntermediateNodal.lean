import IntermediateBounds

set_option maxHeartbeats 8000000
open BigOperators
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace LipschitzNN

namespace Scan

/-- One-state tent update on an arbitrary finite state. -/
noncomputable def tentSigOn {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ) : SigBlock S := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  exact {
    μ := MaxHidden (Unit ⊕ R)
    iμ := inferInstance
    block := embedBlock (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h) }

lemma tentSigOn_eval {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ)
    (x : S → ℝ) (hx : ∀ u, 0 ≤ x u) (hc0 : 0 ≤ c0) :
    (tentSigOn s c hsc c0 t h).evalVec x =
      Function.update x s (max (x s)
        (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0))) := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  let e := splitTwoEquiv s c hsc
  let loc : MaxMid R → ℝ :=
    Sum.elim (fun _ : Unit => x s) (Sum.elim (fun _ : Unit => x c) (fun r => x r.val))
  have hlocal : (fun a : MaxMid R => x (e.symm a)) = loc := by
    funext a
    rcases a with u | a
    · rcases u with ⟨⟩
      change x ((splitTwoEquiv s c hsc).symm (Sum.inl ())) = x s
      rw [splitTwoEquiv_symm_inl]
    · rcases a with u | r
      · rcases u with ⟨⟩
        change x ((splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inl ()))) = x c
        rw [splitTwoEquiv_symm_inr_inl]
      · change x ((splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inr r))) = x r.val
        rw [splitTwoEquiv_symm_inr_inr]
  have hbase := (tentBlock_eval (α := R) c0 t h (x s) (x c)
    (fun r => x r.val) (hx s) (hx c) hc0 (fun r => hx r.val))
  have heval_local :
      (tentBlock (α := R) c0 t h).evalVec (fun a => x (e.symm a)) =
        Sum.elim
          (fun _ : Unit => max (x s) (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0)))
          (Sum.elim (fun _ : Unit => x c) (fun r => x r.val)) := by
    rw [hlocal, hbase]
  funext u
  unfold SigBlock.evalVec
  change IActBlock.evalVec (embedBlock e (tentBlock (α := R) c0 t h)) x u = _
  rw [evalVec_embedBlock e (tentBlock (α := R) c0 t h) x hx]
  change (tentBlock (α := R) c0 t h).evalVec (fun a => x (e.symm a)) (e u) = _
  rw [heval_local]
  by_cases hus : u = s
  · rw [hus, splitTwoEquiv_apply_eq_s s c hsc]
    simp [Sum.elim, Function.update]
  · by_cases huc : u = c
    · rw [huc, splitTwoEquiv_apply_eq_c s c hsc]
      simp [Sum.elim, Function.update, hsc.symm]
    · rw [splitTwoEquiv_apply_of_ne s c u hsc hus huc]
      simp [Sum.elim, Function.update, hus]

lemma tentSigOn_nonneg {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ)
    (x : S → ℝ) (hx : ∀ u, 0 ≤ x u) (hc0 : 0 ≤ c0) :
    ∀ u, 0 ≤ (tentSigOn s c hsc c0 t h).evalVec x u := by
  intro u
  rw [tentSigOn_eval s c hsc c0 t h x hx hc0]
  by_cases hu : u = s
  · rw [hu]
    simp only [Function.update_self]
    exact (hx s).trans (le_max_left _ _)
  · simp [Function.update, hu, hx u]

lemma tentSigOn_range {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h B : ℝ)
    (x : S → ℝ) (hx : ∀ u, 0 ≤ x u) (hxB : ∀ u, x u ≤ B)
    (hc0 : 0 ≤ c0) (hh : 0 ≤ h) (hch : c0 * h / 2 ≤ B) :
    ∀ u, (tentSigOn s c hsc c0 t h).evalVec x u ≤ B := by
  intro u
  rw [tentSigOn_eval s c hsc c0 t h x hx hc0]
  by_cases hu : u = s
  · rw [hu]
    simp only [Function.update_self]
    apply max_le (hxB s)
    have h1 : 0 ≤ max (x c - t) 0 := le_max_right _ _
    have h2 : 0 ≤ max (t - x c) 0 := le_max_right _ _
    have htau : h / 2 - max (x c - t) 0 - max (t - x c) 0 ≤ h / 2 := by linarith
    have hm : c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0) ≤ c0 * (h / 2) :=
      mul_le_mul_of_nonneg_left htau hc0
    have hch' : c0 * (h / 2) = c0 * h / 2 := by ring
    linarith
  · simpa [Function.update, hu] using hxB u

lemma tentSigOn_splitFactor_le {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    (tentSigOn s c hsc c0 t h).splitFactor prev hprev ≤ Real.sqrt (1 + c0 ^ 2) := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  let B : SigBlock (MaxMid R) :=
    { μ := MaxHidden (Unit ⊕ R)
      iμ := inferInstance
      block := tentBlock (α := R) c0 t h }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, tentBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ R))
  have hle := SigBlock.splitFactor_embed_le (splitTwoEquiv s c hsc) B hB prev hprev
  have hg : B.splitFactor (Finset.univ : Finset (Finset (MaxMid R)))
      ⟨∅, Finset.mem_univ _⟩ ≤ Real.sqrt (1 + c0 ^ 2) := by
    simpa [B, SigBlock.splitFactor] using
      (tentBlock_splitFactor_le (α := R) c0 t h
        (Finset.univ : Finset (Finset (MaxMid R))) ⟨∅, Finset.mem_univ _⟩)
  exact hle.trans hg

lemma tentSigOn_depth {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ) :
    (tentSigOn s c hsc c0 t h).depth = 2 := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  change (embedBlock (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h)).hidden.depth = 2
  rw [depth_embedBlock_of_pos (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h)
    (by simp [tentBlock_depth])]
  exact tentBlock_depth c0 t h

lemma tentSigOn_width_le {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ) :
    (tentSigOn s c hsc c0 t h).width ≤ 5 + Fintype.card S := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  change (embedBlock (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h)).hidden.width ≤ _
  have hle := width_embedBlock_le (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h)
  have hw : (tentBlock (α := R) c0 t h).hidden.width = 5 + Fintype.card R :=
    tentBlock_width c0 t h
  have hcard : Fintype.card R ≤ Fintype.card S := Fintype.card_subtype_le _
  exact hle.trans (max_le (by omega) (by omega))

lemma tentSigOn_outAllAdmissible {S : Type} [Fintype S] [DecidableEq S]
    (s c : S) (hsc : s ≠ c) (c0 t h : ℝ) :
    (tentSigOn s c hsc c0 t h).outAllAdmissible := by
  classical
  let R : Type := {u : S // u ≠ s ∧ u ≠ c}
  let B : SigBlock (MaxMid R) :=
    { μ := MaxHidden (Unit ⊕ R)
      iμ := inferInstance
      block := tentBlock (α := R) c0 t h }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, tentBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ R))
  have h := SigBlock.outAllAdmissible_embed (splitTwoEquiv s c hsc) B hB
  simpa [tentSigOn, B, SigBlock.embed] using h

end Scan

/-! ## Nodal scans for the parity hats -/

abbrev NodalState (d q : ℕ) := Fin d ⊕ (Fin q × Bool)

noncomputable def nodalInit {d q : ℕ} (x : Fin d → ℝ) : NodalState d q → ℝ
  | Sum.inl j => x j
  | Sum.inr _ => 0

lemma nodalInit_nonneg {d q : ℕ} {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∀ u, 0 ≤ nodalInit (q := q) x u := by
  intro u
  rcases u with j | u
  · exact hx j
  · simp [nodalInit]

@[simp] lemma nodalInit_inl {d q : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    nodalInit (q := q) x (Sum.inl j) = x j := rfl

@[simp] lemma nodalInit_inr {d q : ℕ} (x : Fin d → ℝ) (u : Fin q × Bool) :
    nodalInit (q := q) x (Sum.inr u) = 0 := rfl

noncomputable def nodalHState {d q : ℕ} (i : Fin q) (γ : Bool) : NodalState d q :=
  Sum.inr (i, γ)

noncomputable def nodalXState {d q : ℕ} (j : Fin d) : NodalState d q :=
  Sum.inl j

lemma nodalHState_ne_xState {d q : ℕ} (i : Fin q) (γ : Bool) (j : Fin d) :
    nodalHState i γ ≠ nodalXState (q := q) j := by
  simp [nodalHState, nodalXState]

lemma nodalXState_ne_hState {d q : ℕ} (j : Fin d) (i : Fin q) (γ : Bool) :
    nodalXState (q := q) j ≠ nodalHState i γ :=
  (nodalHState_ne_xState i γ j).symm

noncomputable def nodalStep {d q K : ℕ} (coord : Fin q → Fin d)
    (i : Fin q) (m : Fin (K + 1)) : Scan.SigBlock (NodalState d q) :=
  let h : ℝ := (K : ℝ)⁻¹
  let γ : Bool := decide (m.val % 2 = 1)
  Scan.tentSigOn (nodalHState i γ) (nodalXState (q := q) (coord i))
    (nodalHState_ne_xState i γ (coord i))
    (Real.sqrt h) ((m.val : ℝ) * h) (2 * h)

lemma interpNodeHat_eq_tent_div {K m : ℕ} (hK : 0 < K) (u : ℝ) :
    interpNodeHat K m u = max (1 - |(K : ℝ) * u - (m : ℝ)|) 0 := by
  unfold interpNodeHat tent
  rfl

lemma nodalCandidate_eq {K m : ℕ} (hK : 0 < K) (u : ℝ) :
    let h : ℝ := (K : ℝ)⁻¹
    let c := Real.sqrt h * (h - |u - (m : ℝ) * h|)
    c = h ^ (3 / 2 : ℝ) * interpNodeHat K m u ∨
      (interpNodeHat K m u = 0 ∧ c ≤ 0) := by
  intro h
  have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hhpos : 0 < h := inv_pos.mpr hpos
  have hh : (K : ℝ) * h = 1 := mul_inv_cancel₀ hpos.ne'
  have habs : |u - (m : ℝ) * h| = h * |(K : ℝ) * u - (m : ℝ)| := by
    calc
      |u - (m : ℝ) * h| = |h * ((K : ℝ) * u - (m : ℝ))| := by
        congr 1
        calc
          u - (m : ℝ) * h = ((K : ℝ) * h) * u - (m : ℝ) * h := by rw [hh]; ring
          _ = h * ((K : ℝ) * u - (m : ℝ)) := by ring
      _ = h * |(K : ℝ) * u - (m : ℝ)| := by
        rw [abs_mul, abs_of_pos hhpos]
  by_cases hge : |(K : ℝ) * u - (m : ℝ)| ≥ 1
  · right
    have hhat : interpNodeHat K m u = 0 := by
      rw [interpNodeHat_eq_tent_div hK]
      exact max_eq_right (by linarith)
    refine ⟨hhat, ?_⟩
    have hdist : h ≤ |u - (m : ℝ) * h| := by
      rw [habs]
      nlinarith [hhpos]
    have hnonpos : h - |u - (m : ℝ) * h| ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hnonpos
  · left
    have hlt : |(K : ℝ) * u - (m : ℝ)| ≤ 1 := le_of_not_ge hge
    have hhat : interpNodeHat K m u = 1 - |(K : ℝ) * u - (m : ℝ)| := by
      rw [interpNodeHat_eq_tent_div hK]
      exact max_eq_left (by linarith)
    rw [hhat]
    have hsub : h - |u - (m : ℝ) * h| = h * (1 - |(K : ℝ) * u - (m : ℝ)|) := by
      rw [habs]
      ring
    rw [hsub]
    have hpow : h ^ (3 / 2 : ℝ) = Real.sqrt h * h := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hhpos]
      rw [Real.rpow_one, Real.sqrt_eq_rpow]
      ring
    rw [hpow]
    ring

lemma nodalStep_eval {d q K : ℕ} (hK : 0 < K) (coord : Fin q → Fin d)
    (i : Fin q) (m : Fin (K + 1)) (x : NodalState d q → ℝ)
    (hx : ∀ u, 0 ≤ x u) :
    (nodalStep (K := K) coord i m).evalVec x =
      Function.update x (nodalHState i (decide (m.val % 2 = 1)))
        (max (x (nodalHState i (decide (m.val % 2 = 1))))
          (((K : ℝ)⁻¹) ^ (3 / 2 : ℝ) * interpNodeHat K m.val
            (x (nodalXState (q := q) (coord i))))) := by
  classical
  let h : ℝ := (K : ℝ)⁻¹
  let c0 := Real.sqrt h
  let t := (m.val : ℝ) * h
  have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hhpos : 0 < h := inv_pos.mpr hpos
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
  have heval := Scan.tentSigOn_eval
    (nodalHState (q := q) (d := d) i (decide (m.val % 2 = 1)))
    (nodalXState (q := q) (d := d) (coord i))
    (nodalHState_ne_xState i (decide (m.val % 2 = 1)) (coord i))
    c0 t (2 * h) x hx hc0
  unfold nodalStep
  dsimp only
  rw [show Scan.tentSigOn (nodalHState i (decide (m.val % 2 = 1)))
        (nodalXState (q := q) (coord i))
        (nodalHState_ne_xState i (decide (m.val % 2 = 1)) (coord i))
        (Real.sqrt ((K : ℝ)⁻¹)) ((m.val : ℝ) * (K : ℝ)⁻¹)
        (2 * (K : ℝ)⁻¹) = _ from rfl]
  rw [heval]
  dsimp [h, c0, t] at *
  rw [show 2 * (K : ℝ)⁻¹ / 2 = (K : ℝ)⁻¹ by ring]
  have hrelu : max (x (nodalXState (q := q) (coord i)) - t) 0 +
      max (t - x (nodalXState (q := q) (coord i))) 0 =
      |x (nodalXState (q := q) (coord i)) - t| := by
    have h := relu_add_neg (x (nodalXState (q := q) (coord i)) - t)
    simpa [neg_sub, sub_eq_add_neg] using h
  rw [show (K : ℝ)⁻¹ - max (x (nodalXState (q := q) (coord i)) - t) 0 -
      max (t - x (nodalXState (q := q) (coord i))) 0 =
      (K : ℝ)⁻¹ - (max (x (nodalXState (q := q) (coord i)) - t) 0 +
        max (t - x (nodalXState (q := q) (coord i))) 0) by ring]
  rw [hrelu]
  have hcand := nodalCandidate_eq (K := K) (m := m.val) hK
    (x (nodalXState (q := q) (coord i)))
  dsimp [h] at hcand
  have hmax : max (x (nodalHState i (decide (m.val % 2 = 1))))
      (Real.sqrt ((K : ℝ)⁻¹) *
        ((K : ℝ)⁻¹ - |x (nodalXState (q := q) (coord i)) -
          (m.val : ℝ) * (K : ℝ)⁻¹|)) =
      max (x (nodalHState i (decide (m.val % 2 = 1))))
        (((K : ℝ)⁻¹) ^ (3 / 2 : ℝ) * interpNodeHat K m.val
          (x (nodalXState (q := q) (coord i)))) := by
    rcases hcand with heq | ⟨hzero, hle⟩
    · rw [heq]
    · have hx0 : 0 ≤ x (nodalHState i (decide (m.val % 2 = 1))) := hx _
      rw [hzero, mul_zero]
      rw [max_eq_left (hle.trans hx0), max_eq_left hx0]
  rw [hmax]

lemma nodalStep_depth {d q K : ℕ} (coord : Fin q → Fin d)
    (i : Fin q) (m : Fin (K + 1)) :
    (nodalStep (K := K) coord i m).depth = 2 :=
  Scan.tentSigOn_depth _ _ _ _ _ _

lemma nodalStep_width_le {d q K : ℕ} (coord : Fin q → Fin d)
    (i : Fin q) (m : Fin (K + 1)) :
    (nodalStep (K := K) coord i m).width ≤ 5 + Fintype.card (NodalState d q) :=
  Scan.tentSigOn_width_le _ _ _ _ _ _

lemma nodalStep_outAllAdmissible {d q K : ℕ} (coord : Fin q → Fin d)
    (i : Fin q) (m : Fin (K + 1)) :
    (nodalStep (K := K) coord i m).outAllAdmissible :=
  Scan.tentSigOn_outAllAdmissible _ _ _ _ _ _

lemma exists_interp_cell {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ k : Fin K, ∃ t : ℝ,
      (K : ℝ) * x = (k : ℝ) + t ∧ 0 ≤ t ∧ t ≤ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hx : x = 1
  · let k : Fin K := ⟨K - 1, by omega⟩
    refine ⟨k, 1, ?_, by norm_num, by norm_num⟩
    subst x
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K)]
      norm_num
    simp [k, hcast]
  · have hxlt : x < 1 := lt_of_le_of_ne hx1 hx
    let n : ℕ := Nat.floor ((K : ℝ) * x)
    have hmul0 : 0 ≤ (K : ℝ) * x := mul_nonneg hKpos.le hx0
    have hmul_lt : (K : ℝ) * x < (K : ℝ) := by
      calc
        (K : ℝ) * x < (K : ℝ) * 1 := mul_lt_mul_of_pos_left hxlt hKpos
        _ = (K : ℝ) := by ring
    have hnlt : n < K := (Nat.floor_lt hmul0).mpr hmul_lt
    have hle : (n : ℝ) ≤ (K : ℝ) * x := Nat.floor_le hmul0
    have hlt : (K : ℝ) * x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    let k : Fin K := ⟨n, hnlt⟩
    let t : ℝ := (K : ℝ) * x - (n : ℝ)
    refine ⟨k, t, ?_, ?_, ?_⟩
    · simp [k, t]
    · dsimp [t, n]
      have h := Nat.floor_le hmul0
      linarith
    · dsimp [t, n]
      have h := Nat.lt_floor_add_one ((K : ℝ) * x)
      linarith

lemma interpNodeHat_eq_zero_of_ne_cell {K : ℕ} {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {m : ℕ} (hm0 : m ≠ k.val) (hm1 : m ≠ k.val + 1) :
    interpNodeHat K m x = 0 := by
  rw [interpNodeHat_eq_cell (K := K) (k := k) (t := t) (x := x) hxK ht0 ht1 m]
  simp [hm0, hm1]

lemma interpNodeHat_ne_zero_cases {K : ℕ} {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {m : ℕ} (hm : interpNodeHat K m x ≠ 0) :
    m = k.val ∨ m = k.val + 1 := by
  by_contra h
  push_neg at h
  exact hm (interpNodeHat_eq_zero_of_ne_cell hxK ht0 ht1 h.1 h.2)

lemma interpNodeHat_eq_tent_sub_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tent (t - 1) = t :=
  tent_sub_one_eq ht0 ht1

lemma decide_mod_two_succ (n : ℕ) :
    decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
  · have hsucc : (n + 1) % 2 = 1 := by omega
    simp [h0, hsucc]
  · have hsucc : (n + 1) % 2 = 0 := by omega
    simp [h1, hsucc]

lemma foldl_max_const {α : Type*} (l : List α) (f : α → ℝ) (z c : ℝ)
    (hz0 : 0 ≤ z) (hzc : c ≤ z) (h : ∀ a ∈ l, f a = 0 ∨ f a = c) :
    l.foldl (fun z a => max z (f a)) z = z := by
  induction l generalizing z with
  | nil => rfl
  | cons a as ih =>
      rw [List.foldl_cons]
      rcases h a (by simp) with h0 | hc
      · rw [h0, max_eq_left hz0]
        exact ih z hz0 hzc (fun b hb => h b (by simp [hb]))
      · rw [hc, max_eq_left hzc]
        exact ih z hz0 hzc (fun b hb => h b (by simp [hb]))

lemma foldl_max_eq_max_of_zero_or {α : Type*} (l : List α) (f : α → ℝ)
    (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hall : ∀ a ∈ l, f a = 0 ∨ f a = c)
    (hex : ∃ a ∈ l, f a = c) :
    l.foldl (fun z a => max z (f a)) b = max b c := by
  induction l generalizing b with
  | nil => rcases hex with ⟨a, ha, _⟩; simp at ha
  | cons a as ih =>
      rw [List.foldl_cons]
      rcases hall a (by simp) with h0 | hc'
      · rw [h0, max_eq_left hb]
        rcases hex with ⟨x, hx, hfx⟩
        rcases List.mem_cons.mp hx with rfl | hxas
        · rw [h0] at hfx
          have hc0 : c = 0 := hfx.symm
          subst c
          have hallzero : ∀ y ∈ as, f y = 0 := by
            intro y hy
            rcases hall y (by simp [hy]) with hy0 | hyc
            · exact hy0
            · simpa using hyc
          rw [max_eq_left hb]
          exact foldl_max_const (l := as) (f := f) (z := b) (c := 0)
            hb hb
            (fun y hy => Or.inl (hallzero y hy))
        · exact ih b hb (fun y hy => hall y (by simp [hy])) ⟨x, hxas, hfx⟩
      · rw [hc']
        have hb' : 0 ≤ max b c := by positivity
        have hcb : c ≤ max b c := le_max_right _ _
        exact foldl_max_const (l := as) (f := f) (z := max b c) (c := c)
          hb' hcb
          (fun y hy => hall y (by simp [hy]))

lemma foldParity_eq_interpHat {K : ℕ} (hK : 0 < K) {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (γ : Bool) {b : ℝ} (hb : 0 ≤ b) :
    let h32 : ℝ := ((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)
    (List.finRange (K + 1)).foldl
        (fun z m => if decide (m.val % 2 = 1) = γ then
          max z (h32 * interpNodeHat K m.val x) else z) b =
      max b (h32 * interpHat K γ x) := by
  classical
  intro h32
  let f : Fin (K + 1) → ℝ := fun m =>
    if decide (m.val % 2 = 1) = γ then h32 * interpNodeHat K m.val x else 0
  have hstep : ∀ (l : List (Fin (K + 1))) (z : ℝ), 0 ≤ z →
      l.foldl (fun z m => if decide (m.val % 2 = 1) = γ then
          max z (h32 * interpNodeHat K m.val x) else z) z =
        l.foldl (fun z m => max z (f m)) z := by
    intro l
    induction l with
    | nil => intro z _; rfl
    | cons m ms ih =>
        intro z hz
        rw [List.foldl_cons, List.foldl_cons]
        by_cases hp : decide (m.val % 2 = 1) = γ
        · simp [hp, f]
          exact ih (max z (h32 * interpNodeHat K m.val x))
            (le_trans hz (le_max_left _ _))
        · simp [hp, f, max_eq_left hz]
          exact ih z hz
  rw [hstep _ b hb]
  have hh32 : 0 ≤ h32 := by dsimp [h32]; positivity
  let m0 : ℕ := if decide (k.val % 2 = 1) = γ then k.val else k.val + 1
  have hm0lt : m0 < K + 1 := by
    dsimp [m0]
    split_ifs <;> omega
  have hm0par : decide (m0 % 2 = 1) = γ := by
    dsimp [m0]
    split_ifs with hk
    · exact hk
    · have hk' : decide (k.val % 2 = 1) = !γ := by
        cases hγ : γ <;> simp_all
      rw [decide_mod_two_succ, hk']
      cases γ <;> simp
  have hm0val : h32 * interpNodeHat K m0 x = h32 * interpHat K γ x := by
    have hcell := interpNodeHat_eq_cell (K := K) (k := k) (t := t) (x := x) hxK ht0 ht1 m0
    have hhat := interpHat_eq_cell (K := K) hK hxK ht0 ht1 γ
    by_cases hk : decide (k.val % 2 = 1) = γ
    · have hm0eq : m0 = k.val := by simp [m0, hk]
      have hnode : interpNodeHat K m0 x = 1 - t := by
        have hcell' := hcell
        rw [hm0eq] at hcell'
        simp at hcell'
        rw [hm0eq, hcell']
        exact tent_eq_one_sub ht0 ht1
      rw [hnode, hhat, if_pos hk]
    · have hkne : m0 = k.val + 1 := by simp [m0, hk]
      have hnode : interpNodeHat K m0 x = t := by
        have hcell' := hcell
        rw [hkne] at hcell'
        simp at hcell'
        rw [hkne, hcell']
        exact tent_sub_one_eq ht0 ht1
      rw [hnode, hhat, if_neg hk]
  have hc0 : 0 ≤ h32 * interpHat K γ x :=
    mul_nonneg hh32 (interpHat_nonneg K γ x)
  have hex : ∃ m ∈ List.finRange (K + 1), f m = h32 * interpHat K γ x := by
    refine ⟨⟨m0, hm0lt⟩, List.mem_finRange _, ?_⟩
    simp only [f, hm0par, if_true]
    exact hm0val
  have hall : ∀ m ∈ List.finRange (K + 1), f m = 0 ∨ f m = h32 * interpHat K γ x := by
    intro m hm
    by_cases hp : decide (m.val % 2 = 1) = γ
    · by_cases hmeq : m.val = m0
      · right
        simp only [f, hp, if_true]
        rw [hmeq]
        exact hm0val
      · left
        simp only [f, hp, if_true]
        have hflip := decide_mod_two_succ k.val
        have hmne_cell : m.val ≠ k.val ∧ m.val ≠ k.val + 1 := by
          constructor
          · intro hmk
            by_cases hk : decide (k.val % 2 = 1) = γ
            · dsimp [m0] at hmeq
              simp [hk, hmk] at hmeq
            · have hγ : decide (k.val % 2 = 1) = γ := by simpa [hmk] using hp
              exact hk hγ
          · intro hmk1
            by_cases hk : decide (k.val % 2 = 1) = γ
            · have hne_succ : decide ((k.val + 1) % 2 = 1) ≠ γ := by
                rw [hflip, hk]
                cases γ <;> simp
              have hγ1 : decide ((k.val + 1) % 2 = 1) = γ := by simpa [hmk1] using hp
              exact hne_succ hγ1
            · have : m0 = k.val + 1 := by simp [m0, hk]
              exact hmeq (hmk1.trans this.symm)
        have hzero : interpNodeHat K m.val x = 0 := by
          apply interpNodeHat_eq_zero_of_ne_cell hxK ht0 ht1 hmne_cell.1 hmne_cell.2
        simp [hzero]
    · left
      simp [f, hp]
  have hmax := foldl_max_eq_max_of_zero_or (List.finRange (K + 1)) f b
    (h32 * interpHat K γ x) hb hc0 hall hex
  simpa [f] using hmax

end LipschitzNN
