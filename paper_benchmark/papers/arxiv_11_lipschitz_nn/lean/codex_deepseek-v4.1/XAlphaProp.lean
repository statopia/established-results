import XAlpha
import ScalarOps
import SharedParallel

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-- Integer shift appearing in the paper's depth parameter for monomial approximation. -/
noncomputable def xalphaLogShift (m : ℕ) : ℕ :=
  Nat.ceil ((Real.logb 2 (90 * (((21 / 10 : ℝ) ^ m) - 1))) / 2)

/-- The paper's integer `D_k` from Proposition `prop:xalpha`. -/
noncomputable def xalphaD (D m : ℕ) : ℕ := D + xalphaLogShift m

lemma one_le_xalphaD {D m : ℕ} (hD : 1 ≤ D) : 1 ≤ xalphaD D m := by
  unfold xalphaD
  omega

lemma sqrt_nat_pow_two_le_self (m : ℕ) :
    Real.sqrt ((2 ^ m : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) := by
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2) m
    simpa using h
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  have hx0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hmul : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    simpa using mul_le_mul_of_nonneg_left hge1 hx0
  nlinarith

lemma xalpha_ssnpp_paper_bound {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt ((2 ^ Nat.clog 2 k : ℕ) : ℝ) *
        (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 k ≤
      Real.sqrt (k : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 k := by
  let m := Nat.clog 2 k
  let S := Real.sqrt (2 * Real.exp 1)
  have hsqrt : Real.sqrt ((2 ^ m : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) :=
    sqrt_nat_pow_two_le_self m
  have hbase_nonneg : 0 ≤ (3 * S) ^ m := by positivity
  have hstep1 : Real.sqrt ((2 ^ m : ℕ) : ℝ) * (3 * S) ^ m ≤
      ((2 : ℝ) ^ m) * (3 * S) ^ m :=
    mul_le_mul_of_nonneg_right hsqrt hbase_nonneg
  have hcollapse : ((2 : ℝ) ^ m) * (3 * S) ^ m = (6 * S) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have hk_ge_one : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (k : ℝ) := by
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ k))
  have hstep2 : (6 * S) ^ m ≤ Real.sqrt (k : ℝ) * (6 * S) ^ m := by
    exact le_mul_of_one_le_left (by positivity) hk_ge_one
  calc
    Real.sqrt ((2 ^ m : ℕ) : ℝ) * (3 * S) ^ m
        ≤ ((2 : ℝ) ^ m) * (3 * S) ^ m := hstep1
    _ = (6 * S) ^ m := hcollapse
    _ ≤ Real.sqrt (k : ℝ) * (6 * S) ^ m := hstep2

/-- Paper-scale monomial approximation, with the two-layer overhead per product block
of the formal binary-product network absorbed into an upper depth bound. -/
theorem prop_xalpha_net {d : ℕ} (_hd : 1 ≤ d) (α : MultiIndex d)
    (k : ℕ) (hk : 2 ≤ k) (hα : multiOrder α ≤ k)
    (D : ℕ) (hD : 1 ≤ D) :
    let m := Nat.clog 2 k
    let Dk := xalphaD D m
    ∃ net : Net d 1,
      net.depth ≤ m * (Dk + 2) + 1 ∧
      net.width ≤ max d (10 * k) ∧
      Net.ssnpp net ≤
        Real.sqrt (k : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m ∧
      (∀ x ∈ cube d, 0 ≤ Net.eval net x ∧ Net.eval net x ≤ 1) ∧
      (∀ x ∈ cube d,
        (∃ i : Fin d, 0 < α i ∧ x.ofLp i = 0) → Net.eval net x = 0) ∧
      (∀ x ∈ cube d,
        |Net.eval net x - monoPowE α x| ≤
          9 * (((21 / 10 : ℝ) ^ m) - 1) * (1 / 2 : ℝ) ^ (2 * Dk)) := by
  classical
  let m := Nat.clog 2 k
  let B := xalphaD D m
  have hB : 1 ≤ B := one_le_xalphaD hD
  obtain ⟨net, hdepth, hwidth, hss, hrange, hzero, herr⟩ :=
    xalpha_approx α k B hk hα hB
  refine ⟨net, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [m, B] using hdepth.le
  · exact hwidth
  · exact hss.trans (xalpha_ssnpp_paper_bound hk)
  · exact hrange
  · exact hzero
  · intro x hx
    have hpowle : ((2 : ℝ) ^ m) ≤ (21 / 10 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ 21 / 10) m
    have hdiff_nonneg : 0 ≤ ((2 : ℝ) ^ m) - 1 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) ≤ 2) m
        simpa using h
      linarith
    have hcoef : 6 * (((2 : ℝ) ^ m) - 1) ≤
        9 * (((21 / 10 : ℝ) ^ m) - 1) := by
      nlinarith
    have hfactor_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (2 * B) := by positivity
    calc
      |Net.eval net x - monoPowE α x|
          ≤ 6 * (((2 : ℝ) ^ m) - 1) * (1 / 2 : ℝ) ^ (2 * B) := by
            simpa [m, B] using herr x hx
      _ ≤ 9 * (((21 / 10 : ℝ) ^ m) - 1) * (1 / 2 : ℝ) ^ (2 * B) :=
            mul_le_mul_of_nonneg_right hcoef hfactor_nonneg

end LipschitzNN
