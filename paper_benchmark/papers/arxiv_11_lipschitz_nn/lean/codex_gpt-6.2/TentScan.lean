import Tent

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

structure TentStep where
  coefficient : ℝ≥0
  center : ℝ
  meshWidth : ℝ

namespace TentStep

noncomputable def candidate (S : TentStep) (x : ℝ) : ℝ :=
  (S.coefficient : ℝ) * tentCandidate S.center S.meshWidth x

noncomputable def value (S : TentStep) (x : ℝ) : ℝ := relu (S.candidate x)

noncomputable def network (S : TentStep) : Network 2 2 :=
  tentInsert S.coefficient S.center S.meshWidth

theorem value_eq (S : TentStep) (x : ℝ) :
    S.value x = (S.coefficient : ℝ) * tent S.center S.meshWidth x :=
  relu_smul S.coefficient _

theorem value_nonneg (S : TentStep) (x : ℝ) : 0 ≤ S.value x := le_max_right _ _

theorem eval_network (S : TentStep) {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x) :
    S.network.eval ![H, x] = ![max H (S.candidate x), x] :=
  tentInsert_eval S.coefficient.coe_nonneg hH hx _ _

def energy (S : TentStep) : ℝ := (S.coefficient : ℝ) ^ 2

theorem ssnp_network (S : TentStep) : (S.network.ssnp : ℝ) ≤ Real.exp (S.energy / 2) := by
  refine (tentInsert_ssnp _ _ _).trans ?_
  unfold energy
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_nonneg _)
  rw [Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  rw [show ((2 : ℕ) : ℝ) * ((S.coefficient : ℝ) ^ 2 / 2) =
    (S.coefficient : ℝ) ^ 2 by push_cast; ring]
  exact (Real.add_one_le_exp _).trans_eq' (add_comm _ _)

end TentStep

noncomputable def tentScan : List TentStep → Network 2 2
  | [] => .identity 2
  | S :: Ss => S.network.comp (tentScan Ss)

theorem tentScan_depth (Ss : List TentStep) : (tentScan Ss).depth = 2 * Ss.length := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih =>
    simp [tentScan, TentStep.network, tentInsert_depth, ih, Nat.mul_succ, add_comm]

theorem tentScan_width (Ss : List TentStep) : (tentScan Ss).width ≤ 5 := by
  induction Ss with
  | nil => norm_num [tentScan, Network.identity, Network.width]
  | cons S Ss ih =>
    exact (Network.width_comp_le _ _).trans (max_le (tentInsert_width _ _ _) ih)

theorem tentScan_ssnp (Ss : List TentStep) :
    ((tentScan Ss).ssnp : ℝ) ≤ Real.exp ((Ss.map TentStep.energy).sum / 2) := by
  induction Ss with
  | nil =>
    simpa [tentScan, Network.identity] using
      (NNReal.coe_le_coe.mpr ((Network.ssnp_output_le (⟨1, 0⟩ : Affine 2 2)).trans
        (spectral_one_le 2)))
  | cons S Ss ih =>
    refine (Network.ssnp_comp_le_real _ _).trans
      ((mul_le_mul S.ssnp_network ih (by positivity) (Real.exp_nonneg _)).trans ?_)
    simp only [List.map_cons, List.sum_cons, ← Real.exp_add]
    rw [add_div]

theorem tentScan_eval (Ss : List TentStep) {x : ℝ} (hx : 0 ≤ x)
    (hdis : Ss.Pairwise (fun S T => S.value x = 0 ∨ T.value x = 0)) :
    (tentScan Ss).eval ![0, x] = ![((Ss.map fun S => S.value x).sum), x] := by
  induction Ss with
  | nil => simp [tentScan, Network.identity, Network.eval, Affine.eval]
  | cons S Ss ih =>
    obtain ⟨hS, hSs⟩ := List.pairwise_cons.mp hdis
    let V := (Ss.map fun T => T.value x).sum
    have hV : 0 ≤ V := List.sum_nonneg fun t ht => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp ht
      exact T.value_nonneg x
    simp only [tentScan, Network.eval_comp, ih hSs, List.map_cons, List.sum_cons]
    rw [S.eval_network hV hx]
    have he : max V (S.candidate x) = S.value x + V := by
      by_cases hz : S.value x = 0
      · have hs : S.candidate x ≤ 0 := by
          exact (le_max_left _ (0 : ℝ)).trans (le_of_eq hz)
        rw [hz, zero_add, max_eq_left (hs.trans hV)]
      · have hz' : V = 0 := by
          apply List.sum_eq_zero
          intro z hz₀
          obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hz₀
          exact (hS T hT).resolve_left hz
        rw [hz', add_zero, max_comm]
        rfl
    rw [he]

noncomputable def gridTentStep (h : ℝ) (i : ℕ) (c : ℝ≥0) : TentStep :=
  ⟨c, ((i : ℝ) + 1/2) * h, h⟩

theorem gridTent_pos_cell {h : ℝ} {i : ℕ} {x : ℝ} {c : ℝ≥0}
    (hp : 0 < (gridTentStep h i c).value x) :
    (i : ℝ) * h < x ∧ x < ((i : ℝ) + 1) * h := by
  rw [TentStep.value_eq] at hp
  have ht : 0 < tent _ _ x := pos_of_mul_pos_right hp c.coe_nonneg
  obtain ⟨hL, hR⟩ := tent_pos_iff.mp ht
  change (↑i + 1/2) * h - h/2 < x at hL
  change x < (↑i + 1/2) * h + h/2 at hR
  exact ⟨by linarith, by linarith⟩

theorem gridTent_disjoint {h x : ℝ} (hh : 0 ≤ h) {i j : ℕ} (hij : i ≠ j) (c e : ℝ≥0) :
    (gridTentStep h i c).value x = 0 ∨ (gridTentStep h j e).value x = 0 := by
  by_contra! hc
  have hi : 0 < (gridTentStep h i c).value x :=
    lt_of_le_of_ne (TentStep.value_nonneg _ _) (Ne.symm hc.1)
  have hj : 0 < (gridTentStep h j e).value x :=
    lt_of_le_of_ne (TentStep.value_nonneg _ _) (Ne.symm hc.2)
  obtain ⟨hiL, hiR⟩ := gridTent_pos_cell hi
  obtain ⟨hjL, hjR⟩ := gridTent_pos_cell hj
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact (hjL.trans (hiR.trans_le (mul_le_mul_of_nonneg_right h' hh))).false
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact (hiL.trans (hjR.trans_le (mul_le_mul_of_nonneg_right h' hh))).false

end LipschitzApproximation
