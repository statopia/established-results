import HighOrder
import ComponentRates

open scoped NNReal

namespace LipschitzApproximation

theorem patchConstant_monotone (d : ℕ) : Monotone (patchConstant d) := by
  intro r u h
  unfold patchConstant
  have hbase : 1 ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    have hs : 1 ≤ Real.sqrt (2 * Real.exp 1) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hclog : Nat.clog 2 (d+r) ≤ Nat.clog 2 (d+u) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_left h d)
  have hp := pow_le_pow_right₀ hbase hclog
  have hh : Real.sqrt ((d : ℝ)+r) ≤ Real.sqrt ((d : ℝ)+u) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (by exact_mod_cast h))
  gcongr

theorem highTaylorTerm_grid_rate {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ W C : ℕ, ∃ G : ℝ, ∀ {f : Point d → ℝ},
      HolderOnCube s 1 f → ∀ {α : MultiIndex d},
      d+1 ≤ order α → order α ≤ degree s → ∀ J : ℕ,
      ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ C * (2^J)^d * (J+1) ∧ N.width ≤ W ∧
        (N.ssnp : ℝ) ≤ G ∧ ∀ x ∈ cube d,
        |taylorTerm (2^J) α f x - N.scalar x.ofLp| ≤ ((2 : ℝ)^J)^(-s) := by
  let u := degree s
  let b := Nat.clog 2 (d+u)
  let c := ⌈s⌉₊ + 2*d+b+1
  let W := (1+d) + max (4*d) (9*leafCount b)
  let C := 4^d*(3 + b*(c+1))
  let G := Real.exp (patchConstant d u * (4 : ℝ)^d)
  refine ⟨W, C, G, ?_⟩
  intro f hf α hα hα' J
  let r := order α
  let k := Nat.clog 2 (d+r)
  let K : ℕ := 2^J
  let m : ℕ := c*(J+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hk : k ≤ b := Nat.clog_mono_right 2 (Nat.add_le_add_left hα' d)
  obtain ⟨N, hNd, hNw, hNs, hNe⟩ := highTaylorTerm_ssnn hK f hf α hα hα' m
  change N.depth = ((K+1)^d * 2^d) * (3+k*(m+1)) at hNd
  have hKbound : K+1 ≤ 2*K := by omega
  have hm : m+1 ≤ (c+1)*(J+1) := by
    change c*(J+1)+1 ≤ _
    rw [Nat.add_mul c 1 (J+1), one_mul]
    omega
  refine ⟨N, by rw [hNd]; positivity, ?_, ?_, ?_, ?_⟩
  · change N.depth ≤ C * K^d * (J+1)
    rw [hNd]
    calc
      _ ≤ ((2*K)^d * 2^d) * (3+b*((c+1)*(J+1))) := by
        gcongr
      _ ≤ ((2*K)^d * 2^d) * ((3+b*(c+1))*(J+1)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul 3 (b*(c+1)) (J+1), Nat.mul_assoc b (c+1) (J+1)]
        exact Nat.add_le_add_right (by omega) _
      _ = _ := by
        unfold C
        rw [mul_pow, show (4 : ℕ) = 2*2 by decide, mul_pow]
        ring
  · change N.width ≤ (1+d) + max (4*d) (9*leafCount b)
    refine hNw.trans (by
      rw [leafCount_eq, leafCount_eq]
      gcongr
      norm_num)
  · exact hNs.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (patchConstant_monotone d hα') (by positivity)))
  · intro x hx
    have he := hNe x hx
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hpow : (1 / (K : ℝ))^r ≤ 1 := by
      exact pow_le_one₀ (by positivity)
        (by simpa using one_div_le_one_div_of_le zero_lt_one hK')
    have hk0 : 0 ≤ (2 : ℝ)^k - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hc : s + 2*d + b ≤ (c : ℝ) := by
      dsimp [c]
      push_cast
      linarith [Nat.le_ceil s]
    have hj : 0 ≤ (J : ℝ) := by positivity
    have hb : (2*d+b : ℝ) - 2*(m+1 : ℕ) ≤ -s*(J : ℝ) := by
      dsimp [m]
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (c:ℝ)-s from by linarith) hj]
    have hrpow : mesh (m+1)^2 = (2 : ℝ)^(-2*((m+1 : ℕ) : ℝ)) := by
      rw [show (-2:ℝ) * ((m+1 : ℕ):ℝ) = -(((m+1)*2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      simp [mesh, pow_mul, inv_pow]
    apply he.trans
    change (4 : ℝ)^d * (1/(K : ℝ))^r * ((2 : ℝ)^k-1) * mesh (m+1)^2 ≤ _
    calc
      _ ≤ (4 : ℝ)^d * (2 : ℝ)^b * mesh (m+1)^2 := by
        have hp : (2 : ℝ)^k-1 ≤ (2 : ℝ)^b :=
          (sub_le_self _ (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) hk)
        gcongr
        simpa using hpow
      _ = (2 : ℝ)^((2*d+b : ℝ)-2*(m+1 : ℕ)) := by
        rw [hrpow, show (4 : ℝ) = 2^2 by norm_num, ← pow_mul,
          ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        push_cast
        congr 1
        ring
      _ ≤ (2 : ℝ)^(-s*(J : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
      _ = _ := by
        rw [mul_comm (-s), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

end LipschitzApproximation
