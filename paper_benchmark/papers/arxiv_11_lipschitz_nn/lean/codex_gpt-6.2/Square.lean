import Network

open scoped BigOperators Matrix NNReal
open WithLp

namespace LipschitzApproximation

noncomputable def mesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_succ (n : ℕ) : mesh (n + 1) = mesh n / 2 := by
  simp [mesh, pow_succ, div_eq_mul_inv]

noncomputable def saw (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => min (saw x n) (mesh n - saw x n)

theorem saw_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ saw x n ∧ saw x n ≤ mesh n := by
  induction n with
  | zero => simpa [saw, mesh] using hx
  | succ n ih =>
    rw [saw, mesh_succ]
    refine ⟨le_min ih.1 (sub_nonneg.mpr ih.2), ?_⟩
    rcases le_total (saw x n) (mesh n - saw x n) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith

theorem saw_succ_abs (x : ℝ) (n : ℕ) :
    saw x (n + 1) = mesh (n + 1) - |saw x n - mesh (n + 1)| := by
  rw [saw, mesh_succ]
  rcases le_total (saw x n) (mesh n / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

noncomputable def squareApprox (n : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 + saw x n * (mesh n - saw x n)

@[simp] theorem squareApprox_zero (x : ℝ) : squareApprox 0 x = x := by
  simp [squareApprox, saw, mesh]
  ring

theorem squareApprox_succ (x : ℝ) (n : ℕ) :
    squareApprox (n + 1) x = squareApprox n x - mesh (n + 1) * saw x (n + 1) := by
  unfold squareApprox
  rw [saw, mesh_succ]
  rcases le_total (saw x n) (mesh n - saw x n) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

theorem squareApprox_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ squareApprox n x := by
  obtain ⟨hn, hb⟩ := saw_mem hx n
  exact add_nonneg (sq_nonneg _) (mul_nonneg hn (sub_nonneg.mpr hb))

theorem squareApprox_error (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |squareApprox n x - x ^ 2| ≤ mesh (n + 1) ^ 2 := by
  obtain ⟨hn, hb⟩ := saw_mem hx n
  rw [squareApprox, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hn (sub_nonneg.mpr hb)),
    mesh_succ]
  nlinarith [sq_nonneg (saw x n - mesh n / 2)]

noncomputable def squareInit : Affine 1 3 :=
  ⟨!![1; -1; 1], ![-(1/2), 1/2, 0]⟩

noncomputable def squareStep (a : ℝ) : Affine 3 3 :=
  ⟨!![-1, -1, 0; 1, 1, 0; a, a, 1], ![a/2, -(a/2), -(a^2)]⟩

def squareRead (a : ℝ) : Affine 3 1 :=
  ⟨!![a, a, 1], ![-(a^2)]⟩

noncomputable def squareTail (n : ℕ) : ℕ → Network 3 1
  | 0 => .output (squareRead (mesh (n + 1)))
  | m + 1 => .hidden (squareStep (mesh (n + 1))) (squareTail (n + 1) m)

noncomputable def squareNetwork (m : ℕ) : Network 1 1 :=
  .hidden squareInit (squareTail 0 m)

noncomputable def squareState (n : ℕ) (x : ℝ) : Vec 3 :=
  let z := saw x n - mesh (n + 1)
  ![relu z, relu (-z), squareApprox n x]

private theorem squareInit_eval {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun i => relu (squareInit.eval ![x] i)) = squareState 0 x := by
  ext i
  fin_cases i <;>
    simp [squareInit, squareState, saw, mesh, Affine.eval,
      relu_of_nonneg hx.1, sub_eq_add_neg, add_comm]

private theorem squareState_sum (n : ℕ) (x : ℝ) :
    squareState n x 0 + squareState n x 1 =
      mesh (n + 1) - saw x (n + 1) := by
  simp only [squareState, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [relu_add_relu_neg, saw_succ_abs]
  ring

private theorem squareStep_eval (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun i => relu ((squareStep (mesh (n + 1))).eval (squareState n x) i)) =
      squareState (n + 1) x := by
  have h0 : (squareStep (mesh (n + 1))).eval (squareState n x) 0 =
      saw x (n + 1) - mesh (n + 1 + 1) := by
    simp [squareStep, Affine.eval, dotProduct, Fin.sum_univ_three]
    rw [mesh_succ (n + 1)]
    linarith [squareState_sum n x]
  have h1 : (squareStep (mesh (n + 1))).eval (squareState n x) 1 =
      -(saw x (n + 1) - mesh (n + 1 + 1)) := by
    simp [squareStep, Affine.eval, dotProduct, Fin.sum_univ_three]
    rw [mesh_succ (n + 1)]
    linarith [squareState_sum n x]
  have h2 : (squareStep (mesh (n + 1))).eval (squareState n x) 2 =
      squareApprox (n + 1) x := by
    simp [squareStep, Affine.eval, dotProduct, Fin.sum_univ_three]
    rw [squareApprox_succ]
    have he : squareState n x 2 = squareApprox n x := rfl
    rw [he]
    nlinarith [squareState_sum n x,
      congrArg (fun r => mesh (n + 1) * r) (squareState_sum n x)]
  ext i
  fin_cases i
  · exact congrArg relu h0
  · exact congrArg relu h1
  · change relu ((squareStep (mesh (n + 1))).eval (squareState n x) 2) =
      squareApprox (n + 1) x
    rw [h2, relu_of_nonneg (squareApprox_nonneg _ hx)]

private theorem squareRead_eval (n : ℕ) (x : ℝ) :
    (squareRead (mesh (n + 1))).eval (squareState n x) 0 =
      squareApprox (n + 1) x := by
  simp [squareRead, Affine.eval, dotProduct, Fin.sum_univ_three]
  rw [squareApprox_succ]
  have he : squareState n x 2 = squareApprox n x := rfl
  rw [he]
  nlinarith [congrArg (fun r => mesh (n + 1) * r) (squareState_sum n x)]

theorem squareTail_eval (m n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (squareTail n m).scalar (squareState n x) = squareApprox (n + m + 1) x := by
  induction m generalizing n with
  | zero => exact squareRead_eval n x
  | succ m ih =>
    change (squareTail (n + 1) m).scalar
      (fun i => relu ((squareStep (mesh (n + 1))).eval (squareState n x) i)) = _
    rw [squareStep_eval n hx, ih]
    congr 2
    omega

theorem squareNetwork_eval (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (squareNetwork m).scalar ![x] = squareApprox (m + 1) x := by
  change (squareTail 0 m).scalar (fun i => relu (squareInit.eval ![x] i)) = _
  rw [squareInit_eval hx, squareTail_eval _ _ hx, Nat.zero_add]

theorem squareTail_depth (m n : ℕ) : (squareTail n m).depth = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [squareTail, Network.depth, ih]

theorem squareTail_width (m n : ℕ) : (squareTail n m).width = 3 := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [squareTail, Network.width, ih]

theorem squareNetwork_depth (m : ℕ) : (squareNetwork m).depth = m + 1 := by
  simp [squareNetwork, Network.depth, squareTail_depth]

theorem squareNetwork_width (m : ℕ) : (squareNetwork m).width = 3 := by
  simp [squareNetwork, Network.width, squareTail_width]

theorem squareNetwork_error (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(squareNetwork m).scalar ![x] - x ^ 2| ≤ mesh (m + 2) ^ 2 := by
  rw [squareNetwork_eval m hx]
  exact squareApprox_error _ hx

theorem fract_add_eq (a b : ℝ) :
    Int.fract (a + b) = if Int.fract a + Int.fract b < 1
      then Int.fract a + Int.fract b else Int.fract a + Int.fract b - 1 := by
  obtain ⟨z, hz⟩ := Int.fract_add a b
  have hu : z ≤ 0 := by
    exact_mod_cast (show (z : ℝ) ≤ 0 by linarith [Int.fract_add_le a b])
  have hl : -1 ≤ z := by
    exact_mod_cast (show (-1 : ℝ) ≤ z by linarith [Int.fract_add_fract_le a b])
  by_cases h : Int.fract a + Int.fract b < 1
  · rw [if_pos h]
    have hz0 : z = 0 := by
      have hz' : (-1 : ℤ) < z := by
        exact_mod_cast (show (-1 : ℝ) < z by linarith [Int.fract_nonneg (a + b)])
      omega
    simp [hz0] at hz
    linarith
  · rw [if_neg h]
    have hz1 : z = -1 := by
      have hz' : z < 0 := by
        exact_mod_cast (show (z : ℝ) < 0 by linarith [Int.fract_lt_one (a + b)])
      omega
    simp [hz1] at hz
    linarith

private noncomputable def residue (n : ℕ) (x : ℝ) : ℝ :=
  mesh n * Int.fract (x / mesh n)

private theorem saw_residue (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    saw x n = residue n x ∨ saw x n = mesh n - residue n x := by
  induction n with
  | zero =>
    rcases hx.2.eq_or_lt with he | h
    · right
      simp [he, residue, saw, mesh]
    · left
      have hf : Int.fract x = x := (Int.fract_eq_iff).mpr ⟨hx.1, h, 0, by simp⟩
      simpa [saw, residue, mesh] using hf.symm
  | succ n ih =>
    have hred : saw x (n + 1) = min (residue n x) (mesh n - residue n x) := by
      rw [saw]
      rcases ih with h | h
      · rw [h]
      · rw [h, sub_sub_cancel, min_comm]
    have hhalf : x / mesh (n + 1) = x / mesh n + x / mesh n := by
      rw [mesh_succ]
      field_simp [(mesh_pos n).ne']
      ring
    rw [hred]
    simp only [residue, hhalf, fract_add_eq]
    let v := Int.fract (x / mesh n)
    change min (mesh n * v) (mesh n - mesh n * v) =
        mesh (n + 1) * (if v + v < 1 then v + v else v + v - 1) ∨ _
    change _ ∨ min (mesh n * v) (mesh n - mesh n * v) =
        mesh (n + 1) - mesh (n + 1) * (if v + v < 1 then v + v else v + v - 1)
    by_cases h : v + v < 1
    · left
      rw [if_pos h, min_eq_left, mesh_succ]
      · ring
      · nlinarith [mul_nonneg (mesh_pos n).le (show 0 ≤ 1 - (v + v) by linarith)]
    · right
      rw [if_neg h, min_eq_right, mesh_succ]
      · ring
      · nlinarith [mul_nonneg (mesh_pos n).le (show 0 ≤ v + v - 1 by linarith)]

theorem squareApprox_residue (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    squareApprox n x - x ^ 2 =
      mesh n ^ 2 * Int.fract (x / mesh n) * (1 - Int.fract (x / mesh n)) := by
  rcases saw_residue n hx with h | h <;>
    rw [squareApprox, h, residue] <;> ring

private theorem not_both_init (I : Finset (Fin 3)) (hI : squareInit.admissible I) :
    ¬ (0 ∈ I ∧ 1 ∈ I) := by
  rintro ⟨h0, h1⟩
  refine hI 0 h0 1 h1 (by decide) ⟨?_, ?_⟩
  · intro j
    fin_cases j
    norm_num [squareInit]
  · norm_num [squareInit]

private theorem not_both_step (a : ℝ) (I : Finset (Fin 3))
    (hI : (squareStep a).admissible I) : ¬ (0 ∈ I ∧ 1 ∈ I) := by
  rintro ⟨h0, h1⟩
  refine hI 0 h0 1 h1 (by decide) ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [squareStep]
  · simp [squareStep]

private theorem paired_mask_square (I : Finset (Fin 3))
    (hI : ¬ (0 ∈ I ∧ 1 ∈ I)) (x : Vec 3) :
    (maskVec I x 0 + maskVec I x 1) ^ 2 + maskVec I x 2 ^ 2 ≤
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_cases h0 : 0 ∈ I <;> by_cases h1 : 1 ∈ I <;> by_cases h2 : 2 ∈ I
  all_goals
    first
    | exact (hI ⟨h0, h1⟩).elim
    | simp [maskVec, h0, h1, h2];
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem squareInit_factor :
    (splitFactor squareInit.weight squareInit.selections (fullSelection 1) : ℝ) ≤
      Real.sqrt 2 := by
  apply splitFactor_le_of_sq _ _ _ (Real.sqrt_nonneg _)
  intro I hI J hJ x
  have h := not_both_init I (Affine.mem_selections.mp hI)
  have hJu : J = Finset.univ := by simpa [fullSelection] using hJ
  subst J
  rw [masked_mulVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Fin.sum_univ_three, Fin.sum_univ_one]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  all_goals
    first
    | exact (h ⟨h0, h1⟩).elim
    | simp [squareInit, maskVec, h0, h1, h2, dotProduct]; nlinarith [sq_nonneg (x 0)]

private theorem shear_bound {a : ℝ} (ha : 0 ≤ a) (v w : ℝ) :
    v ^ 2 + (a * v + w) ^ 2 ≤ (Real.exp (a / 2)) ^ 2 * (v ^ 2 + w ^ 2) := by
  let lam := (Real.sqrt (a ^ 2 + 4) + a) / 2
  have hroot := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 by positivity)
  have hroot' : a < Real.sqrt (a ^ 2 + 4) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg ha (Real.sqrt_nonneg (a ^ 2 + 4)))]
  have hlampos : 0 < lam := by dsimp [lam]; linarith
  have hlama : a < lam := by dsimp [lam]; linarith
  have hlam : lam ^ 2 = 1 + a * lam := by dsimp [lam]; nlinarith
  let E := Real.exp (a / 2)
  have hEpos : 0 < E := Real.exp_pos _
  have hEsinh := (Real.self_le_sinh_iff).mpr (show 0 ≤ a / 2 by positivity)
  rw [Real.sinh_eq] at hEsinh
  change a / 2 ≤ (E - Real.exp (-(a / 2))) / 2 at hEsinh
  rw [Real.exp_neg, ← show E = Real.exp (a / 2) from rfl] at hEsinh
  have hE : 1 + a * E ≤ E ^ 2 := by
    have hw := mul_le_mul_of_nonneg_right (show a ≤ E - E⁻¹ by linarith) hEpos.le
    rw [sub_mul, inv_mul_cancel₀ hEpos.ne'] at hw
    nlinarith
  have hle : lam ≤ E := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < lam + E - a by linarith)
    nlinarith
  have he : lam * (lam ^ 2 * (v ^ 2 + w ^ 2) - (v ^ 2 + (a * v + w) ^ 2)) =
      a * (v - lam * w) ^ 2 := by
    linear_combination (lam * (v ^ 2 + w ^ 2) + a * v ^ 2) * hlam
  have hn : v ^ 2 + (a * v + w) ^ 2 ≤ lam ^ 2 * (v ^ 2 + w ^ 2) := by
    have hh : 0 ≤ lam * (lam ^ 2 * (v ^ 2 + w ^ 2) - (v ^ 2 + (a * v + w) ^ 2)) := by
      rw [he]
      positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hlampos)
  exact hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlampos.le hle _) (by positivity))

private theorem squareStep_factor {a : ℝ} (ha : 0 ≤ a) (J : Finset (Finset (Fin 3)))
    (hJ : ∀ j ∈ J, ¬ ((0 : Fin 3) ∈ j ∧ 1 ∈ j)) :
    (splitFactor (squareStep a).weight (squareStep a).selections J : ℝ) ≤
      Real.exp (a / 2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.exp_nonneg _)
  intro I hI j hj x
  have hout := not_both_step a I (Affine.mem_selections.mp hI)
  have hin := paired_mask_square j (hJ j hj) x
  rw [masked_mulVec, Fin.sum_univ_three, Fin.sum_univ_three]
  let y := maskVec j x
  calc
    _ ≤ (y 0 + y 1) ^ 2 + (a * (y 0 + y 1) + y 2) ^ 2 := by
      change maskVec I ((squareStep a).weight *ᵥ y) 0 ^ 2 +
        maskVec I ((squareStep a).weight *ᵥ y) 1 ^ 2 +
        maskVec I ((squareStep a).weight *ᵥ y) 2 ^ 2 ≤ _
      by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
        by_cases h2 : (2 : Fin 3) ∈ I
      all_goals
        first
        | exact (hout ⟨h0, h1⟩).elim
        | simp [maskVec, squareStep, h0, h1, h2, dotProduct, Fin.sum_univ_three];
            nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (a * (y 0 + y 1) + y 2)]
    _ ≤ (Real.exp (a / 2)) ^ 2 * ((y 0 + y 1) ^ 2 + y 2 ^ 2) :=
      shear_bound ha _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hin (sq_nonneg _)

private theorem squareRead_factor {a : ℝ} (ha : 0 ≤ a) (J : Finset (Finset (Fin 3)))
    (hJ : ∀ j ∈ J, ¬ ((0 : Fin 3) ∈ j ∧ 1 ∈ j)) :
    (splitFactor (squareRead a).weight (fullSelection 1) J : ℝ) ≤
      Real.exp (a / 2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.exp_nonneg _)
  intro I hI j hj x
  have hIu : I = Finset.univ := by simpa [fullSelection] using hI
  subst I
  have hin := paired_mask_square j (hJ j hj) x
  rw [masked_mulVec, Fin.sum_univ_one, Fin.sum_univ_three]
  let y := maskVec j x
  calc
    _ = (a * (y 0 + y 1) + y 2) ^ 2 := by
      change maskVec Finset.univ ((squareRead a).weight *ᵥ y) 0 ^ 2 = _
      simp [squareRead, maskVec, dotProduct, Fin.sum_univ_three]
      ring
    _ ≤ (y 0 + y 1) ^ 2 + (a * (y 0 + y 1) + y 2) ^ 2 := by
      linarith [sq_nonneg (y 0 + y 1)]
    _ ≤ (Real.exp (a / 2)) ^ 2 * ((y 0 + y 1) ^ 2 + y 2 ^ 2) :=
      shear_bound ha _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hin (sq_nonneg _)

private theorem squareTail_ssnp (m n : ℕ) (J : Finset (Finset (Fin 3)))
    (hJ : ∀ j ∈ J, ¬ ((0 : Fin 3) ∈ j ∧ 1 ∈ j)) :
    ((squareTail n m).splitProductFrom J : ℝ) ≤ Real.exp (mesh n / 2) := by
  induction m generalizing n J with
  | zero =>
    exact (squareRead_factor (mesh_pos _).le J hJ).trans
      (Real.exp_le_exp.mpr (by rw [mesh_succ]; linarith [mesh_pos n]))
  | succ m ih =>
    simp only [squareTail, Network.splitProductFrom, NNReal.coe_mul]
    refine (mul_le_mul (squareStep_factor (mesh_pos _).le J hJ)
      (ih (n + 1) _ (fun j hj => not_both_step _ j (Affine.mem_selections.mp hj)))
      (by positivity) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, mesh_succ n]
    ring_nf
    exact le_rfl

theorem squareNetwork_ssnp (m : ℕ) :
    ((squareNetwork m).ssnp : ℝ) ≤ Real.sqrt (2 * Real.exp 1) := by
  simp only [squareNetwork, Network.ssnp, Network.splitProductFrom, NNReal.coe_mul]
  refine (mul_le_mul squareInit_factor (squareTail_ssnp _ _ _ (fun j hj =>
    not_both_init j (Affine.mem_selections.mp hj))) (by positivity)
    (Real.sqrt_nonneg _)).trans ?_
  have hexp : Real.exp (mesh 0 / 2) = Real.sqrt (Real.exp 1) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (mesh 0 / 2)), ← Real.exp_nat_mul]
    norm_num [mesh]
  rw [hexp, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

end LipschitzApproximation
