import Rates

namespace LipschitzApproximation

theorem zeroth_dyadic_depth_bound {d J : ℕ} (hd : 0 < d) (hJ : 0 < J) :
    (J+1)^(d+1) ≤ 3*(2^J)^d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  calc
    (J+1) ^ (n+1+1) = (J+1)^2 * (J+1)^n := by
      rw [show n+1+1 = 2+n by omega, pow_add]
    _ ≤ (3*2^J) * (2^J)^n :=
      Nat.mul_le_mul (dyadic_quadratic_bound hJ)
        (Nat.pow_le_pow_left (dyadic_linear_bound J) _)
    _ = _ := by rw [pow_succ]; ring

theorem low_dyadic_depth_bound {d J : ℕ} (hd : 0 < d) (hJ : 0 < J) :
    (J+1 : ℝ) * ((J+2 : ℝ)/(3/2 : ℝ))^(d-1) ≤ ((2 : ℝ)^J)^d := by
  let K : ℝ := 2^J
  have hJK : (J+1 : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast dyadic_linear_bound J
  have hK2 : (2 : ℝ) ≤ K := by
    have h : (2 : ℝ)^1 ≤ (2 : ℝ)^J := pow_le_pow_right₀ (by norm_num) hJ
    simpa [K] using h
  have hJ2 : ((J+2 : ℝ)/(3/2 : ℝ)) ≤ K := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3/2)).mpr
    linarith
  have he : d-1+1 = d := Nat.sub_add_cancel hd
  calc
    _ ≤ K * K^(d-1) :=
      mul_le_mul hJK (pow_le_pow_left₀ (by positivity) hJ2 _) (by positivity) (by positivity)
    _ = K^d := by rw [← pow_succ', he]

theorem choose_component_exponent {s C M : ℝ} (hs : 0 ≤ s) (hC : 0 < C) (hM : 0 < M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ J : ℕ, C*(2 : ℝ)^(-B*((J : ℝ)+1)) ≤
      (2 : ℝ)^(-s*(J : ℝ))/(2*M) := by
  let E := max 0 (Real.logb 2 (2*M*C))
  let B := s + E
  have hE : 0 ≤ E := le_max_left _ _
  have hEC : Real.logb 2 (2*M*C) ≤ E := le_max_right _ _
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < 2*M*C := by positivity
  have hEC' : 2*M*C ≤ (2 : ℝ)^E := (Real.logb_le_iff_le_rpow htwo hpos).mp hEC
  refine ⟨B, add_nonneg hs hE, ?_⟩
  intro J
  have hα : -B*((J : ℝ)+1) + E ≤ -s*(J : ℝ) := by
    dsimp [B]
    nlinarith [mul_nonneg hE (Nat.cast_nonneg (α := ℝ) J)]
  apply (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
  calc
    _ = (2 : ℝ)^(-B*((J : ℝ)+1)) * (2*M*C) := by ring
    _ ≤ (2 : ℝ)^(-B*((J : ℝ)+1)) * (2 : ℝ)^E :=
      mul_le_mul_of_nonneg_left hEC' (by positivity)
    _ = (2 : ℝ)^(-B*((J : ℝ)+1)+E) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le htwo.le hα

end LipschitzApproximation
