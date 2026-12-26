import ProductTree
import TaylorGrid

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

def selectAndPad {d n : ℕ} (select : Fin n → Fin d) (padding : ℕ) :
    Affine d (n + padding) :=
  ⟨Fin.append (fun i j => if j = select i then 1 else 0) (fun _ _ => 0),
    Fin.append (fun _ => 0) (fun _ => 1)⟩

theorem selectAndPad_eval {d n : ℕ} (select : Fin n → Fin d) (padding : ℕ)
    (x : Vec d) :
    (selectAndPad select padding).eval x = Fin.append (fun i => x (select i)) (fun _ => 1) := by
  funext i
  refine Fin.addCases (m := n) (n := padding) ?_ ?_ i <;> intro j
  · simp [selectAndPad, Affine.eval, Matrix.mulVec, dotProduct, ite_mul]
  · simp [selectAndPad, Affine.eval, Matrix.mulVec, dotProduct]

theorem selectAndPad_norm {d n : ℕ} (select : Fin n → Fin d) (padding : ℕ) :
    (spectral (selectAndPad select padding).weight : ℝ) ≤ Real.sqrt n := by
  apply spectral_le_of_sq _ (Real.sqrt_nonneg _)
  intro x
  rw [Fin.sum_univ_add, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [selectAndPad, Matrix.mulVec, dotProduct, Fin.append_left, Fin.append_right, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, zero_pow two_ne_zero, add_zero]
  calc
    _ ≤ ∑ _ : Fin n, ∑ j, x j ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ (select i))
    _ = _ := by simp

noncomputable def productTreeAt (m k n : ℕ) (h : n = leafCount k) : Network n 1 :=
  h.symm ▸ productTree m k

theorem productTreeAt_properties (m k n : ℕ) (h : n = leafCount k) :
    (productTreeAt m (k + 1) (leafCount (k + 1)) rfl).width ≤ 9 * leafCount k ∧
      (productTreeAt m k n h).depth = k * (m + 1) ∧
      ((productTreeAt m k n h).ssnp : ℝ) ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ k := by
  subst n
  exact ⟨productTree_width_succ _ _, productTree_depth _ _, productTree_ssnp _ _⟩

theorem productTreeAt_width_succ (m k n : ℕ) (h : n = leafCount (k + 1)) :
    (productTreeAt m (k + 1) n h).width ≤ 9 * leafCount k := by
  subst n
  exact productTree_width_succ _ _

theorem productTreeAt_error (m k n : ℕ) (h : n = leafCount k) (x : Vec n)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |(productTreeAt m k n h).scalar x - (∏ i, x i)| ≤
      (2 ^ k - 1 : ℝ) * mesh (m + 1) ^ 2 := by
  subst n
  obtain ⟨h0, h1⟩ := productTree_error (m := m) x hx
  change |(productTree m k).scalar x - (∏ i, x i)| ≤ _
  rwa [abs_sub_comm, abs_of_nonneg h0]

private theorem log2_pow_le_clog (k : ℕ) (hk : 2 ≤ k) :
    0 < Nat.clog 2 k ∧ leafCount (Nat.clog 2 k - 1) ≤ k := by
  have hpos := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 0) (x := k)).mpr (by simp; omega)
  exact ⟨hpos, by
    rw [leafCount_eq]
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hpos (by decide))).le⟩

theorem monomial_ssnn {d k : ℕ} (hk : 2 ≤ k) (α : MultiIndex d) (hα : order α ≤ k)
    (m : ℕ) :
    ∃ N : Network d 1,
      N.depth = Nat.clog 2 k * (m + 1) ∧
      N.width ≤ max d (10 * k) ∧
      (N.ssnp : ℝ) ≤ Real.sqrt k * (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 k ∧
      ∀ x : Point d, x ∈ cube d →
        |N.scalar x.ofLp - monomial α x| ≤
          (2 ^ Nat.clog 2 k - 1 : ℝ) * mesh (m + 1) ^ 2 := by
  let l := Nat.clog 2 k
  let n := leafCount l
  have hn : k ≤ n := by
    dsimp [n, l]
    rw [leafCount_eq]
    exact Nat.le_pow_clog (by decide) _
  have hlen : order α + (n - order α) = n := Nat.add_sub_of_le (hα.trans hn)
  let P := selectAndPad (coordinateOfSlot α) (n - order α)
  let T := productTreeAt m l (order α + (n - order α)) hlen
  let N : Network d 1 := T.comp (.output P)
  obtain ⟨hl, hprev⟩ := log2_pow_le_clog k hk
  change 0 < l at hl
  change leafCount (l - 1) ≤ k at hprev
  obtain ⟨_, hd, hs⟩ := productTreeAt_properties m l _ hlen
  have hTw : T.width ≤ 9 * leafCount (l - 1) := by
    have hls : l - 1 + 1 = l := Nat.sub_add_cancel hl
    have hlen' : order α + (n - order α) = leafCount (l - 1 + 1) := by simpa only [hls] using hlen
    simpa only [hls] using productTreeAt_width_succ m (l - 1) _ hlen'
  have hNw : n ≤ 10 * k := by
    have hls : l - 1 + 1 = l := Nat.sub_add_cancel hl
    dsimp [n]
    rw [← hls, leafCount]
    omega
  have hP : ((Network.output P).ssnp : ℝ) ≤ Real.sqrt k := by
    have hps := NNReal.coe_le_coe.mpr (Network.ssnp_output_le P)
    exact hps.trans ((selectAndPad_norm _ _).trans (Real.sqrt_le_sqrt (by exact_mod_cast hα)))
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · simpa [N, Network.depth] using hd
  · have hp : (Network.output P).width = max d n := by
      simp [Network.width, hlen]
    apply (T.width_comp_le (.output P)).trans
    rw [hp]
    exact max_le ((hTw.trans (by omega)).trans (le_max_right _ _))
      (max_le_max_left _ hNw)
  · exact (Network.ssnp_comp_le_real T (.output P)).trans (by
      rw [mul_comm (Real.sqrt k)]
      exact mul_le_mul hs hP (by positivity) (by positivity))
  · intro x hx
    have hz : ∀ i, P.eval x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      rw [selectAndPad_eval]
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa using hx (coordinateOfSlot α j)
      · intro j
        simp
    have he : (∏ i, P.eval x.ofLp i) = monomial α x := by
      rw [selectAndPad_eval, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one, monomial]
      exact prod_coordinates α x.ofLp
    change |(T.comp (.output P)).eval x.ofLp 0 - monomial α x| ≤ _
    rw [Network.eval_comp, ← he]
    exact productTreeAt_error m l _ hlen _ hz

end LipschitzApproximation
