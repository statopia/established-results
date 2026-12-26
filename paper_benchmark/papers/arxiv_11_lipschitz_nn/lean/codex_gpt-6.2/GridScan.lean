import TentScan

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private def scanInput : Affine 1 2 := ⟨!![0; 1], 0⟩

private def scanRead : Affine 2 1 := ⟨!![1, 0], 0⟩

private theorem scanInput_norm : (spectral scanInput.weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  simp [scanInput, dotProduct, Fin.sum_univ_two]

private theorem scanRead_norm : (spectral scanRead.weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  simp [scanRead, dotProduct, Fin.sum_univ_two, sq_nonneg]

noncomputable def gridScan {K : ℕ} (h : ℝ) (c : Fin K → ℝ≥0) : Network 1 1 :=
  (Network.output scanRead).comp
    ((tentScan (List.ofFn fun i : Fin K => gridTentStep h i.val (c i))).comp
      (Network.output scanInput))

theorem gridScan_depth {K : ℕ} (h : ℝ) (c : Fin K → ℝ≥0) :
    (gridScan h c).depth = 2 * K := by
  simp [gridScan, Network.depth, tentScan_depth]

theorem gridScan_width {K : ℕ} (h : ℝ) (c : Fin K → ℝ≥0) :
    (gridScan h c).width ≤ 5 := by
  apply (Network.width_comp_le _ _).trans
  apply max_le (by decide)
  apply (Network.width_comp_le _ _).trans
  exact max_le (tentScan_width _) (by decide)

theorem gridScan_ssnp {K : ℕ} (h : ℝ) (c : Fin K → ℝ≥0) :
    ((gridScan h c).ssnp : ℝ) ≤ Real.exp ((∑ i, (c i : ℝ)^2)/2) := by
  have hI : ((Network.output scanInput).ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans scanInput_norm
  have hO : ((Network.output scanRead).ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans scanRead_norm
  have hscan :
      ((tentScan (List.ofFn fun i : Fin K => gridTentStep h i.val (c i))).ssnp : ℝ) ≤
        Real.exp ((∑ i, (c i : ℝ)^2)/2) := by
    simpa [List.map_ofFn, Function.comp_def, List.sum_ofFn, TentStep.energy, gridTentStep]
      using tentScan_ssnp (List.ofFn fun i : Fin K => gridTentStep h i.val (c i))
  unfold gridScan
  refine (Network.ssnp_comp_le_real _ _).trans (le_trans
    (mul_le_mul hO ((Network.ssnp_comp_le_real _ _).trans
      (mul_le_mul hscan hI (by positivity) (Real.exp_nonneg _))) (by positivity) zero_le_one) ?_)
  simp

theorem gridScan_eval {K : ℕ} (h : ℝ) (hh : 0 ≤ h) (c : Fin K → ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) :
    (gridScan h c).scalar ![x] =
      ∑ i, (c i : ℝ) * tent (((i.val : ℝ)+1/2)*h) h x := by
  let ss := List.ofFn fun i : Fin K => gridTentStep h i.val (c i)
  have hs : ss.Pairwise (fun S T => S.value x = 0 ∨ T.value x = 0) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact gridTent_disjoint hh (Nat.ne_of_lt hij) _ _
  have hi : scanInput.eval ![x] = ![0, x] := by
    funext i
    fin_cases i <;> simp [scanInput, Affine.eval]
  unfold gridScan Network.scalar
  rw [Network.eval_comp, Network.eval_comp]
  change scanRead.eval ((tentScan ss).eval (scanInput.eval ![x])) 0 = _
  rw [hi, tentScan_eval ss hx hs]
  simp [scanRead, Affine.eval, ss, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    TentStep.value_eq, gridTentStep]

end LipschitzApproximation
