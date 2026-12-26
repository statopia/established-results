import GadgetsFine

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators
namespace LipschitzNN

lemma maxMinLayer1_boundOn_any' (m : ℕ) (prev : Finset (Finset (Fin (2 + m)))) :
    Layer.BoundOn (maxMinLayer1 m).W (maxMinLayer1 m).b prev 1 := by
  have hb : Layer.Bound (maxMinLayer1 m).W (maxMinLayer1 m).b 1 := by
    refine Layer.rowBound _ _ 1 (by norm_num) ?_ ?_
    · intro i j hij hno
      simpa using maxMinV_dot_zero (m := m) hij hno
    · intro i
      rw [maxMinLayer1]
      simpa using (maxMinV_row_sq (m := m) i).le
  exact Layer.boundOn_of_bound hb prev

lemma maxMinAct_eval {m : ℕ} {rho : ℝ} (z : Fin (2 + m) → ℝ) :
    ActNet.evalVec (ActNet.append (ActNet.start (maxMinLayer1 m)) (maxMinLayer2 rho m)) z =
      reluVec (Net.evalVec (maxMinNet rho m) z) := by
  simp [maxMinNet, ActNet.finish, ActNet.start, ActNet.evalVec_append,
    ActNet.evalVec_id, Net.evalVec]

lemma max_eq_add_abs (u v : ℝ) : max u v = (u + v + |u - v|) / 2 := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left hvu, abs_of_nonneg (by linarith)]; ring

lemma maxMinAct_one_eval (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ActNet.evalVec (ActNet.append (ActNet.start (maxMinLayer1 1)) (maxMinLayer2 1 1)) ![u, v, w] =
      ![max u v, w] := by
  rw [maxMinAct_eval]
  have hev : Net.evalVec (maxMinNet 1 1) ![u, v, w] =
      ![((u + v + |u - v|) / 2), w] := by
    have h := maxMinNet_evalVec (m := 1) (rho := 1) (Or.inl rfl) ![u, v, w]
      (by intro j; fin_cases j; simp [hw])
    funext i
    have hi := congrFun h i
    fin_cases i
    · simpa [Matrix.cons_val_zero] using hi
    · simpa [Matrix.cons_val_one, Matrix.head_cons] using hi
  rw [hev]
  funext i
  fin_cases i
  · have hmax : 0 ≤ (u + v + |u - v|) / 2 := by
      rw [← max_eq_add_abs]
      exact le_trans hu (le_max_left u v)
    simp [reluVec, hmax, max_eq_add_abs]
  · simp [reluVec, hw]

lemma max_mul_nonneg {c t : ℝ} (hc : 0 ≤ c) : max (c * t) 0 = c * max t 0 := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    exact max_mul_pos hcpos t

noncomputable def tentFirstLayer' (c t : ℝ) : Layer 4 2 where
  W := Matrix.of fun i j =>
    if i.val = 0 then if j.val = 0 then 1 else 0
    else if i.val = 1 then if j.val = 0 then 0 else 1
    else if i.val = 2 then if j.val = 0 then 0 else c
    else if j.val = 0 then 0 else -c
  b := fun i =>
    if i.val = 2 then -c * t else if i.val = 3 then c * t else 0

noncomputable def tentMiddleLayer' (c h : ℝ) : Layer 3 4 where
  W := Matrix.of fun i j =>
    if i.val = 0 then if j.val = 0 then 1 else 0
    else if i.val = 1 then if j.val = 2 ∨ j.val = 3 then -1 else 0
    else if j.val = 1 then 1 else 0
  b := fun i => if i.val = 1 then c * h / 2 else 0

lemma tentFirst_apply' (c t : ℝ) (z : Fin 2 → ℝ) :
    (tentFirstLayer' c t).apply z = ![z 0, z 1, c * z 1 - c * t, -c * z 1 + c * t] := by
  ext i
  fin_cases i <;>
    simp [tentFirstLayer', Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

lemma tentFirst_relu' (c t : ℝ) (hc : 0 ≤ c) (z : Fin 2 → ℝ) :
    reluVec ((tentFirstLayer' c t).apply z) =
      ![max (z 0) 0, max (z 1) 0, c * max (z 1 - t) 0, c * max (t - z 1) 0] := by
  rw [tentFirst_apply']
  funext i
  fin_cases i
  · simp [reluVec]
  · simp [reluVec]
  · simp [reluVec]
    rw [show c * z 1 - c * t = c * (z 1 - t) by ring]
    exact max_mul_nonneg hc
  · simp [reluVec]
    rw [show -(c * z 1) + c * t = c * (t - z 1) by ring]
    exact max_mul_nonneg hc

lemma tentMiddle_apply' (c h : ℝ) (u : Fin 4 → ℝ) :
    (tentMiddleLayer' c h).apply u = ![u 0, c * h / 2 - u 2 - u 3, u 1] := by
  ext i
  fin_cases i <;> simp [tentMiddleLayer', Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma tentInsert_eval' (c t h H x : ℝ) (hc : 0 ≤ c) (hH : 0 ≤ H) (hx : 0 ≤ x) :
    ActNet.evalVec (((((ActNet.start (tentFirstLayer' c t)).append (tentMiddleLayer' c h)).append
      (maxMinLayer1 1)).append (maxMinLayer2 1 1))) ![H, x] =
      ![max H (c * (h / 2 - max (x - t) 0 - max (t - x) 0)), x] := by
  let a := max (x - t) 0
  let b := max (t - x) 0
  have hfirst : reluVec ((tentFirstLayer' c t).apply ![H, x]) =
      ![H, x, c * a, c * b] := by
    rw [tentFirst_relu' c t hc]
    simp [a, b, hH, hx]
  have hmid : reluVec ((tentMiddleLayer' c h).apply ![H, x, c * a, c * b]) =
      ![H, max (c * h / 2 - c * a - c * b) 0, x] := by
    rw [tentMiddle_apply']
    funext i
    fin_cases i <;> simp [reluVec, hH, hx]
  simp only [ActNet.evalVec_append, ActNet.start, ActNet.evalVec_relu, ActNet.evalVec_id]
  rw [hfirst, hmid]
  change ActNet.evalVec (ActNet.append (ActNet.start (maxMinLayer1 1)) (maxMinLayer2 1 1))
    ![H, max (c * h / 2 - c * a - c * b) 0, x] = _
  rw [maxMinAct_one_eval]
  · congr 1
    rw [← max_assoc]
    have hHV : 0 ≤ max H (c * h / 2 - c * a - c * b) :=
      le_trans hH (le_max_left H (c * h / 2 - c * a - c * b))
    rw [max_eq_left hHV]
    congr 1
    dsimp [a, b]
    ring
  · exact hH
  · exact le_max_right (c * h / 2 - c * a - c * b) 0
  · exact hx

end LipschitzNN
