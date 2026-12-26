import ApproximationClass
import TaylorMultiIndex

open scoped BigOperators

namespace LipschitzApproximation

theorem holder_grid_rate_finish {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s)
    {C₀ W₀ : ℕ} {G₀ E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hN : ∀ {f : Point d → ℝ}, HolderOnCube s 1 f → ∀ J : ℕ, 0 < J →
      ∃ N : Network d 1, N.depth ≤ C₀*(2^J)^d*(J+1) ∧ N.width ≤ W₀ ∧
        (N.ssnp : ℝ) ≤ G₀ ∧ ∀ x ∈ cube d,
          |taylorGrid (2^J) (degree s) f x - N.scalar x.ofLp| ≤ E₀*((2:ℝ)^J)^(-s)) :
    ∃ C G : ℝ, ∃ W : ℕ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < W ∧
      ∀ {B₀ : ℝ} {f : Point d → ℝ}, 0 ≤ B₀ → HolderOnCube s B₀ f →
        ∀ D : ℕ, 0 < D → ∃ N : Network d 1,
          IsSSNN N (targetDepth C D) W (max 1 B₀ * G) ∧
          uniformError f N ≤ C * B₀ * (D : ℝ) ^ (-s/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs₁ : 1 < s := by linarith
  have hs₀ : 0 < s := zero_lt_one.trans hs₁
  have hu : 0 < degree s := by
    by_contra! hn
    have he := (degree_fraction hs₀).2
    simp only [Nat.le_zero.mp hn, Nat.cast_zero, sub_zero] at he
    linarith
  let E := (d:ℝ)^(degree s)*(Real.sqrt d)^s+E₀
  let C := max 1 (max ((C₀:ℝ)*2^(d+1)) (E*(2:ℝ)^s))
  let G := max 1 G₀
  let W := max W₀ (max d 1)
  have hC : 1 ≤ C := le_max_left _ _
  have hG : 1 ≤ G := le_max_left _ _
  have hW : 0 < W := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,G,W,hC,hG,hW,?_⟩
  intro B₀ f hB₀ hH D hD
  rcases hB₀.eq_or_lt with rfl | hB₀
  · obtain ⟨N, hN₀, hNe⟩ := zeroNetwork_correct d (targetDepth C D)
    refine ⟨N, ⟨hN₀.1, hN₀.2.1.trans (le_max_right _ _), hN₀.2.2.trans (by
      rw [max_eq_left zero_le_one, one_mul]
      exact zero_le_one.trans hG)⟩, ?_⟩
    apply uniformError_le_of_pointwise
    intro x hx
    simp [hH.eq_zero_on_cube hx, hNe]
  · let f' := fun x => B₀⁻¹ * f x
    let J := gridLevel d D
    let K := 2^J
    have hH' : HolderOnCube s 1 f' := HolderOnCube.normalize hB₀ hH
    obtain ⟨N,hNd,hNw,hNg,hNe⟩ := hN hH' J (gridLevel_pos _ _)
    have hK : 0 < K := pow_pos (by decide) _
    have herror (x : Point d) (hx : x ∈ cube d) :
        |f' x - N.scalar x.ofLp| ≤ C * (D:ℝ)^(-s/(d:ℝ)) := by
      have hT := holder_taylorGrid_error hs₀ hu zero_le_one hK hH' hx
      have hK' : (K:ℝ) = (2:ℝ)^J := by simp [K]
      rw [hK',mul_one] at hT
      have hE : 0 ≤ E := by dsimp [E]; positivity
      calc
        _ ≤ |f' x - taylorGrid K (degree s) f' x| +
            |taylorGrid K (degree s) f' x - N.scalar x.ofLp| := abs_sub_le _ _ _
        _ ≤ E * ((2:ℝ)^J)^(-s) := (add_le_add hT (hNe x hx)).trans_eq (by dsimp [E]; ring)
        _ ≤ C * (D:ℝ)^(-s/(d:ℝ)) := by
          refine (mul_le_mul_of_nonneg_left (grid_rate_bounds hd hD hs₀.le).2 hE).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    have hdepth : N.depth ≤ targetDepth C D := by
      refine (grid_depth_le_target hd hD hNd).trans ?_
      unfold targetDepth
      apply Nat.ceil_mono
      have hlog : 0 ≤ Real.logb 2 (2*(D:ℝ)) := by
        apply Real.logb_nonneg (by norm_num)
        have h' : (1:ℝ) ≤ D := by exact_mod_cast hD
        linarith
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    let M := 1+C*(D:ℝ)^(-s/(d:ℝ))
    have hlow (x : Point d) (hx : x ∈ cube d) : -M ≤ N.scalar x.ofLp := by
      have hf := (abs_le.mp (hH'.bound_value hx)).1
      have he := (abs_le.mp (herror x hx)).2
      change -(1+C*(D:ℝ)^(-s/(d:ℝ))) ≤ _
      linarith
    obtain ⟨P,hP,hPe⟩ := N.pad_to_depth hdepth (hNw.trans (le_max_left _ _))
      (hNg.trans (le_max_right _ _)) hlow
    obtain ⟨Q,hQ,hQe⟩ := restore_scale hB₀ (zero_le_one.trans hG)
      ((le_max_right _ _).trans (le_max_right _ _)) hP
      (fun x hx => by rw [hPe x hx]; exact herror x hx)
    exact ⟨Q,hQ,hQe.trans_eq (by ring)⟩

end LipschitzApproximation
