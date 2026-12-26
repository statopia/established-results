import TensorDecompose
import Restriction
import ScannerScalar

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

namespace Scan

/-- The closed cell containing `z ∈ [0,1]`, taking the last cell at the right endpoint. -/
noncomputable def cellOf (K : ℕ) (hK : 0 < K) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Fin K := by
  classical
  exact if hz : z = 1 then ⟨K - 1, by omega⟩ else
    ⟨Nat.floor ((K : ℝ) * z), by
      have hzlt : z < 1 := lt_of_le_of_ne hz1 hz
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hlt : (K : ℝ) * z < (K : ℝ) := by simpa using mul_lt_mul_of_pos_left hzlt hKpos
      rw [Nat.floor_lt' (by omega : K ≠ 0)]
      exact hlt⟩

lemma cellOf_spec (K : ℕ) (hK : 0 < K) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((cellOf K hK z hz0 hz1 : ℕ) : ℝ) / (K : ℝ) ≤ z ∧
      z ≤ (((cellOf K hK z hz0 hz1 : ℕ) : ℝ) + 1) / (K : ℝ) := by
  classical
  unfold cellOf
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hz : z = 1
  · rw [dif_pos hz]
    change ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ z ∧
      z ≤ (((K - 1 : ℕ) : ℝ) + 1) / (K : ℝ)
    constructor
    · rw [div_le_iff₀ hKpos]
      have : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      nlinarith [hz]
    · rw [le_div_iff₀ hKpos]
      have hc : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        exact_mod_cast (by omega : K - 1 + 1 = K)
      rw [hc]
      nlinarith [hz]
  · rw [dif_neg hz]
    change ((Nat.floor ((K : ℝ) * z) : ℕ) : ℝ) / (K : ℝ) ≤ z ∧
      z ≤ (((Nat.floor ((K : ℝ) * z) : ℕ) : ℝ) + 1) / (K : ℝ)
    constructor
    · have hfl := Nat.floor_le (mul_nonneg hKpos.le hz0)
      rw [div_le_iff₀ hKpos]
      simpa [mul_comm] using hfl
    · have hfl := Nat.lt_succ_floor ((K : ℝ) * z)
      have hcast : ((Nat.floor ((K : ℝ) * z) + 1 : ℕ) : ℝ) =
          (Nat.floor ((K : ℝ) * z) : ℝ) + 1 := by norm_num
      have hfl' : (K : ℝ) * z < (Nat.floor ((K : ℝ) * z) : ℝ) + 1 := by
        simpa [hcast] using hfl
      rw [le_div_iff₀ hKpos]
      nlinarith

/-- The cell index of every coordinate of a point in the unit cube. -/
noncomputable def cellVec {d : ℕ} (K : ℕ) (hK : 0 < K) {x : E d} (hx : x ∈ cube d) :
    Fin d → Fin K :=
  fun i => cellOf K hK (x.ofLp i) (hx i).1 (hx i).2

lemma cellVec_spec {d : ℕ} (K : ℕ) (hK : 0 < K) {x : E d} (hx : x ∈ cube d) (i : Fin d) :
    ((cellVec K hK hx i : ℕ) : ℝ) / (K : ℝ) ≤ x.ofLp i ∧
      x.ofLp i ≤ (((cellVec K hK hx i : ℕ) : ℝ) + 1) / (K : ℝ) := by
  exact cellOf_spec K hK (x.ofLp i) (hx i).1 (hx i).2

/-- The midpoint vector of a closed grid cell. -/
noncomputable def cellMidpoint {d K : ℕ} (a : Fin d → Fin K) : E d :=
  WithLp.toLp 2 (fun i => (((a i : ℕ) : ℝ) + (1 / 2 : ℝ)) / (K : ℝ))

@[simp] lemma cellMidpoint_apply {d K : ℕ} (a : Fin d → Fin K) (i : Fin d) :
    (cellMidpoint a).ofLp i = (((a i : ℕ) : ℝ) + (1 / 2 : ℝ)) / (K : ℝ) := rfl

lemma cellMidpoint_mem_cube {d K : ℕ} (hK : 0 < K) (a : Fin d → Fin K) :
    cellMidpoint (d := d) (K := K) a ∈ cube d := by
  intro i
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ha0 : 0 ≤ ((a i : ℕ) : ℝ) := by positivity
  have ha1 : ((a i : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
    have : (a i).val + 1 ≤ K := Nat.succ_le_of_lt (a i).isLt
    exact_mod_cast this
  constructor
  · simp only [cellMidpoint_apply]
    positivity
  · simp only [cellMidpoint_apply]
    apply (div_le_iff₀ hKpos).2
    nlinarith [ha1, hKpos]

lemma cellMidpoint_margin {d K : ℕ} (hK : 0 < K) (a : Fin d → Fin K) (i : Fin d) :
    (1 / (K : ℝ)) / 2 ≤ (cellMidpoint (d := d) (K := K) a).ofLp i ∧
      (cellMidpoint (d := d) (K := K) a).ofLp i ≤ 1 - (1 / (K : ℝ)) / 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ha1 : ((a i : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
    have : (a i).val + 1 ≤ K := Nat.succ_le_of_lt (a i).isLt
    exact_mod_cast this
  constructor
  · simp only [cellMidpoint_apply]
    have hEq : (1 / (K : ℝ)) / 2 = (1 / 2 : ℝ) / (K : ℝ) := by
      field_simp [ne_of_gt hKpos]
    rw [hEq]
    field_simp [ne_of_gt hKpos]
    nlinarith
  · simp only [cellMidpoint_apply]
    have hmul : (1 - (K : ℝ)⁻¹ / 2) * (K : ℝ) = (K : ℝ) - 1 / 2 := by
      field_simp [ne_of_gt hKpos]
    have hdiv : (1 : ℝ) / (K : ℝ) = (K : ℝ)⁻¹ := one_div _
    rw [hdiv]
    rw [div_le_iff₀ hKpos]
    rw [hmul]
    nlinarith [ha1]

end Scan

end LipschitzNN
