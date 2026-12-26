import MaxMin
import Scale

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

noncomputable def tentCandidate (t h x : ℝ) : ℝ := h / 2 - relu (x - t) - relu (t - x)

noncomputable def tent (t h x : ℝ) : ℝ := relu (tentCandidate t h x)

theorem tentCandidate_eq (t h x : ℝ) :
    tentCandidate t h x = h / 2 - |x - t| := by
  unfold tentCandidate
  rw [show t - x = -(x - t) by ring, sub_sub, relu_add_relu_neg]

theorem tent_pos_iff {t h x : ℝ} :
    0 < tent t h x ↔ t - h / 2 < x ∧ x < t + h / 2 := by
  simp only [tent, relu, tentCandidate_eq, lt_max_iff, lt_self_iff_false, or_false, sub_pos, abs_lt]
  constructor <;> intro h' <;> exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

theorem tent_nonneg (t h x : ℝ) : 0 ≤ tent t h x := le_max_right _ _

theorem tent_le_half {h : ℝ} (hh : 0 ≤ h) (t x : ℝ) : tent t h x ≤ h / 2 := by
  rw [tent, relu, tentCandidate_eq]
  exact max_le (sub_le_self _ (abs_nonneg _)) (by positivity)

private def tentHidden (c t : ℝ) : Affine 2 4 :=
  ⟨!![1, 0; 0, 1; 0, c; 0, -c], ![0, 0, -c*t, c*t]⟩

private noncomputable def tentRead (c h : ℝ) : Affine 4 3 :=
  ⟨!![1, 0, 0, 0; 0, 0, -1, -1; 0, 1, 0, 0], ![0, c*h/2, 0]⟩

private noncomputable def tentPrep (c t h : ℝ) : Network 2 3 :=
  .hidden (tentHidden c t) (.output (tentRead c h))

noncomputable def tentInsert (c t h : ℝ) : Network 2 2 :=
  (maxMinCarry true 1).comp (tentPrep c t h)

private theorem tentPrep_eval {c H x : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hx : 0 ≤ x)
    (t h : ℝ) :
    (tentPrep c t h).eval ![H, x] = ![H, c * tentCandidate t h x, x] := by
  have hs (a : ℝ) : relu (c * a) = c * relu a := relu_smul ⟨c, hc⟩ a
  have he : (fun i => relu ((tentHidden c t).eval ![H, x] i)) =
      (![H, x, c * relu (x - t), c * relu (t - x)] : Vec 4) := by
    funext i
    fin_cases i
    · simp [tentHidden, Affine.eval, relu_of_nonneg hH]
    · simp [tentHidden, Affine.eval, relu_of_nonneg hx]
    · simp [tentHidden, Affine.eval]
      rw [show x * c + -(c * t) = c * (x - t) by ring, hs]
    · simp [tentHidden, Affine.eval]
      rw [show -(x * c) + c * t = c * (t - x) by ring, hs]
  simp only [tentPrep, Network.eval]
  rw [he]
  funext i
  fin_cases i <;> simp [tentRead, Affine.eval, tentCandidate] <;> ring

theorem tentInsert_eval {c H x : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hx : 0 ≤ x)
    (t h : ℝ) :
    (tentInsert c t h).eval ![H, x] = ![max H (c * tentCandidate t h x), x] := by
  rw [tentInsert, Network.eval_comp, tentPrep_eval hc hH hx]
  have he := maxMinCarry_eval true 1 H (c * tentCandidate t h x) ![x]
    (fun i => by fin_cases i; exact hx)
  have hpre : Fin.append ![H, c * tentCandidate t h x] ![x] =
      (![H, c * tentCandidate t h x, x] : Vec 3) := by
    funext i
    fin_cases i <;> rfl
  have hpost : Fin.append ![max H (c * tentCandidate t h x)] ![x] =
      (![max H (c * tentCandidate t h x), x] : Vec 2) := by
    funext i
    fin_cases i <;> rfl
  simp only [if_true] at he
  rw [← hpre, ← hpost]
  exact he

private theorem tentHidden_pair (c t : ℝ) (I : Finset (Fin 4))
    (hI : (tentHidden c t).admissible I) : ¬ (2 ∈ I ∧ 3 ∈ I) := by
  rintro ⟨h2, h3⟩
  apply hI 2 h2 3 h3 (by decide)
  constructor
  · intro j
    fin_cases j <;> simp [tentHidden]
  · simp [tentHidden]

private theorem tentHidden_factor (c t : ℝ) :
    (splitFactor (tentHidden c t).weight (tentHidden c t).selections (fullSelection 2) : ℝ)
      ≤ Real.sqrt (1 + c ^ 2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.sqrt_nonneg _)
  intro I hI J hJ x
  have hpair := tentHidden_pair c t I (Affine.mem_selections.mp hI)
  have hJu : J = Finset.univ := by simpa [fullSelection] using hJ
  subst J
  rw [masked_mulVec, Real.sq_sqrt (by positivity), sum_fin_four, Fin.sum_univ_two]
  by_cases h0 : (0 : Fin 4) ∈ I <;> by_cases h1 : (1 : Fin 4) ∈ I <;>
    by_cases h2 : (2 : Fin 4) ∈ I <;> by_cases h3 : (3 : Fin 4) ∈ I
  all_goals
    first
    | exact (hpair ⟨h2, h3⟩).elim
    | norm_num [maskVec, tentHidden, h0, h1, h2, h3, dotProduct, Fin.sum_univ_two,
        ]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
          sq_nonneg (c * x 0), sq_nonneg (c * x 1)]

private theorem tentRead_factor (c t h : ℝ) :
    (splitFactor (tentRead c h).weight (fullSelection 3) (tentHidden c t).selections : ℝ) ≤ 1 := by
  apply splitFactor_le_of_sq _ _ _ zero_le_one
  intro I hI J hJ x
  have hpair := tentHidden_pair c t J (Affine.mem_selections.mp hJ)
  have hIu : I = Finset.univ := by simpa [fullSelection] using hI
  subst I
  have hy : (tentRead c h).weight *ᵥ maskVec J x =
      (![maskVec J x 0, -maskVec J x 2 - maskVec J x 3, maskVec J x 1] : Vec 3) := by
    funext i
    fin_cases i <;> simp [tentRead, Matrix.mulVec, dotProduct, sum_fin_four] <;> ring
  rw [masked_mulVec, hy, Fin.sum_univ_three, sum_fin_four, one_pow, one_mul]
  change maskVec J x 0 ^ 2 + (-maskVec J x 2 - maskVec J x 3) ^ 2 + maskVec J x 1 ^ 2 ≤ _
  by_cases h0 : (0 : Fin 4) ∈ J <;> by_cases h1 : (1 : Fin 4) ∈ J <;>
    by_cases h2 : (2 : Fin 4) ∈ J <;> by_cases h3 : (3 : Fin 4) ∈ J
  all_goals
    first
    | exact (hpair ⟨h2, h3⟩).elim
    | norm_num [maskVec, tentRead, h0, h1, h2, h3, dotProduct, sum_fin_four]; nlinarith [sq_nonneg (x 0),
          sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem tentInsert_depth (c t h : ℝ) : (tentInsert c t h).depth = 2 := by
  rw [tentInsert, Network.depth_comp]
  rfl

theorem tentInsert_width (c t h : ℝ) : (tentInsert c t h).width ≤ 5 := by
  exact (Network.width_comp_le _ _).trans (max_le (maxMinCarry_width_le _ _)
    (by norm_num [tentPrep, Network.width]))

theorem tentInsert_ssnp (c t h : ℝ) :
    ((tentInsert c t h).ssnp : ℝ) ≤ Real.sqrt (1 + c ^ 2) := by
  have hmax : ((maxMinCarry true 1).ssnp : ℝ) ≤ 1 := by exact_mod_cast maxMinCarry_ssnp true 1
  have hprep : ((tentPrep c t h).ssnp : ℝ) ≤ Real.sqrt (1 + c ^ 2) := by
    simp only [tentPrep, Network.ssnp, Network.splitProductFrom, NNReal.coe_mul]
    exact (mul_le_mul (tentHidden_factor c t) (tentRead_factor c t h)
      (by positivity) (Real.sqrt_nonneg _)).trans (mul_one _).le
  exact (Network.ssnp_comp_le_real _ _).trans
    ((mul_le_mul hmax hprep (by positivity) zero_le_one).trans (one_mul _).le)

end LipschitzApproximation
