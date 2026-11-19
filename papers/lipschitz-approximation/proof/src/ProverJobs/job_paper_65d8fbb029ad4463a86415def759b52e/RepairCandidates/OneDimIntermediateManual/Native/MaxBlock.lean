import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem inter_one_zero_univariate_max_block : ∀ (j k : ℕ) (hk : k < Statlib.Imported.OneDimIntermediateManual.Kj j) (a : ℝ),
    ∃ (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
      (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
      (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
      (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ),
      Statlib.Imported.OneDimIntermediateManual.blockRho V1 b1 R1 c1 V2 b2 W2 ≤ Real.sqrt (1 + a ^ 2) ∧
        ∀ (Ibar P N x : ℝ), 0 ≤ P → 0 ≤ N → 0 ≤ Ibar → x ∈ Set.Icc (0 : ℝ) 1 →
          Statlib.Imported.OneDimIntermediateManual.blockMap V1 b1 R1 c1 V2 b2 W2 b3 (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) =
            Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (max P (Statlib.Imported.OneDimIntermediateManual.qplus j k a x)) (max N (Statlib.Imported.OneDimIntermediateManual.qminus j k a x)) x := by
  /- @proof-region region.native.InterOne.MaxBlock begin -/
  classical
  have statopia_math_node_3414639992_143d9355 : (∀ t : ℝ, Statlib.Imported.OneDimIntermediateManual.relu t - Statlib.Imported.OneDimIntermediateManual.relu (-t) = t ∧ Statlib.Imported.OneDimIntermediateManual.relu t + Statlib.Imported.OneDimIntermediateManual.relu (-t) = |t|) ∧
      (∀ t : ℝ, 0 ≤ t → Statlib.Imported.OneDimIntermediateManual.relu t = t) ∧
        (∀ a : ℝ, 0 ≤ Statlib.Imported.OneDimIntermediateManual.coeffPlus a ∧ 0 ≤ Statlib.Imported.OneDimIntermediateManual.coeffMinus a ∧ a = Statlib.Imported.OneDimIntermediateManual.coeffPlus a - Statlib.Imported.OneDimIntermediateManual.coeffMinus a ∧
          Statlib.Imported.OneDimIntermediateManual.coeffPlus a ^ 2 + Statlib.Imported.OneDimIntermediateManual.coeffMinus a ^ 2 = a ^ 2 ∧
            1 + Statlib.Imported.OneDimIntermediateManual.coeffPlus a ^ 2 + Statlib.Imported.OneDimIntermediateManual.coeffMinus a ^ 2 = 1 + a ^ 2) ∧
          (∀ x m : ℝ, Statlib.Imported.OneDimIntermediateManual.relu (x - m) - Statlib.Imported.OneDimIntermediateManual.relu (m - x) = x - m ∧
            Statlib.Imported.OneDimIntermediateManual.relu (x - m) + Statlib.Imported.OneDimIntermediateManual.relu (m - x) = |x - m|) := by
    have hpos : ∀ t : ℝ, 0 ≤ t → Statlib.Imported.OneDimIntermediateManual.relu t = t := by
      intro t ht
      show max t 0 = t
      exact le_antisymm (max_le le_rfl ht) (le_max_left t 0)
    have hneg : ∀ t : ℝ, t ≤ 0 → Statlib.Imported.OneDimIntermediateManual.relu t = 0 := by
      intro t ht
      show max t 0 = 0
      exact le_antisymm (max_le ht le_rfl) (le_max_right t 0)
    have hmain : ∀ t : ℝ, Statlib.Imported.OneDimIntermediateManual.relu t - Statlib.Imported.OneDimIntermediateManual.relu (-t) = t ∧ Statlib.Imported.OneDimIntermediateManual.relu t + Statlib.Imported.OneDimIntermediateManual.relu (-t) = |t| := by
      intro t
      rcases le_total 0 t with h | h
      · rw [hpos t h, hneg (-t) (by linarith)]
        exact ⟨by ring, by rw [abs_of_nonneg h]; ring⟩
      · rw [hneg t h, hpos (-t) (by linarith)]
        exact ⟨by ring, by rw [abs_of_nonpos h]; ring⟩
    refine ⟨hmain, hpos, ?_, ?_⟩
    · intro a
      show 0 ≤ Statlib.Imported.OneDimIntermediateManual.relu a ∧ 0 ≤ Statlib.Imported.OneDimIntermediateManual.relu (-a) ∧ a = Statlib.Imported.OneDimIntermediateManual.relu a - Statlib.Imported.OneDimIntermediateManual.relu (-a) ∧
        Statlib.Imported.OneDimIntermediateManual.relu a ^ 2 + Statlib.Imported.OneDimIntermediateManual.relu (-a) ^ 2 = a ^ 2 ∧ 1 + Statlib.Imported.OneDimIntermediateManual.relu a ^ 2 + Statlib.Imported.OneDimIntermediateManual.relu (-a) ^ 2 = 1 + a ^ 2
      rcases le_total 0 a with h | h
      · rw [hpos a h, hneg (-a) (by linarith)]
        exact ⟨h, le_refl 0, by ring, by ring, by ring⟩
      · rw [hneg a h, hpos (-a) (by linarith)]
        exact ⟨le_refl 0, by linarith, by ring, by ring, by ring⟩
    · intro x m
      have hsub : m - x = -(x - m) := by ring
      have h1 : Statlib.Imported.OneDimIntermediateManual.relu (m - x) = Statlib.Imported.OneDimIntermediateManual.relu (-(x - m)) := congrArg Statlib.Imported.OneDimIntermediateManual.relu hsub
      have hx := hmain (x - m)
      exact ⟨by rw [h1]; exact hx.1, by rw [h1]; exact hx.2⟩
  have statopia_math_node_3148098113_e4fd0bbe : ∀ (u v : ℝ),
    max u v = (Real.sqrt 2)⁻¹ *
      (Statlib.Imported.OneDimIntermediateManual.relu ((u + v) / Real.sqrt 2) - Statlib.Imported.OneDimIntermediateManual.relu (-((u + v) / Real.sqrt 2)) +
        Statlib.Imported.OneDimIntermediateManual.relu ((u - v) / Real.sqrt 2) + Statlib.Imported.OneDimIntermediateManual.relu ((v - u) / Real.sqrt 2)) := by
    intro u v
    obtain ⟨hrelu1, -, -, -⟩ := statopia_math_node_3414639992_143d9355
    have hbracket : Statlib.Imported.OneDimIntermediateManual.relu ((u + v) / Real.sqrt 2) - Statlib.Imported.OneDimIntermediateManual.relu (-((u + v) / Real.sqrt 2)) +
          Statlib.Imported.OneDimIntermediateManual.relu ((u - v) / Real.sqrt 2) + Statlib.Imported.OneDimIntermediateManual.relu ((v - u) / Real.sqrt 2)
        = (u + v) / Real.sqrt 2 + |(u - v) / Real.sqrt 2| := by
      have hA := (hrelu1 ((u + v) / Real.sqrt 2)).1
      have hB := (hrelu1 ((u - v) / Real.sqrt 2)).2
      rw [show -((u - v) / Real.sqrt 2) = (v - u) / Real.sqrt 2 by ring] at hB
      linarith
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinvsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
      rw [← pow_two, inv_pow, hs2, inv_eq_one_div]
    have hkey : ∀ r : ℝ, (Real.sqrt 2)⁻¹ * (r / Real.sqrt 2) = r / 2 := by
      intro r
      calc (Real.sqrt 2)⁻¹ * (r / Real.sqrt 2)
          = (Real.sqrt 2)⁻¹ * (r * (Real.sqrt 2)⁻¹) := by rw [div_eq_mul_inv]
        _ = r * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
        _ = r * ((1 : ℝ) / 2) := by rw [hinvsq]
        _ = r / 2 := by ring
    have hspos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have habs : |(u - v) / Real.sqrt 2| = |u - v| / Real.sqrt 2 := by
      rw [abs_div, abs_of_pos hspos]
    have hstep : (Real.sqrt 2)⁻¹ * ((u + v) / Real.sqrt 2 + |(u - v) / Real.sqrt 2|)
        = (u + v) / 2 + |u - v| / 2 := by
      rw [habs, mul_add]
      simp only [hkey]
  
    rw [hbracket, hstep]
    rcases le_total u v with h | h
    · have hmax : max u v = v := le_antisymm (max_le h le_rfl) (le_max_right u v)
      rw [hmax, abs_of_nonpos (by linarith : u - v ≤ 0)]
      ring
    · have hmax : max u v = u := le_antisymm (max_le le_rfl h) (le_max_left u v)
      rw [hmax, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - v)]
      ring
  have statopia_math_node_2728361849_1a6414bf : ∀ (j k : ℕ) (hk : k < Statlib.Imported.OneDimIntermediateManual.Kj j) (a : ℝ)
    (Ibar P N x : ℝ) (hP : 0 ≤ P) (hN : 0 ≤ N) (hI : 0 ≤ Ibar)
    (hx : x ∈ Set.Icc (0 : ℝ) 1),
    Statlib.Imported.OneDimIntermediateManual.blockMap
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1] : Matrix (Fin 5) (Fin 4) ℝ)
      (![0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.mjk j k, Statlib.Imported.OneDimIntermediateManual.mjk j k] : Fin 5 → ℝ)
      (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.coeffPlus a, -Statlib.Imported.OneDimIntermediateManual.coeffPlus a; 0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.coeffMinus a, -Statlib.Imported.OneDimIntermediateManual.coeffMinus a; 0, 0, 0, 1, -1] : Matrix (Fin 6) (Fin 5) ℝ)
      (![0, 0, 0, Statlib.Imported.OneDimIntermediateManual.coeffPlus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.coeffMinus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.mjk j k] : Fin 6 → ℝ)
      (!![1, 0, 0, 0, 0, 0;
         0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0, 0;
         0, -(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0, 0;
         0, (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0, 0;
         0, -(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0, 0;
         0, 0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0;
         0, 0, -(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0;
         0, 0, (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0;
         0, 0, -(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0;
         0, 0, 0, 0, 0, 1] : Matrix (Fin 10) (Fin 6) ℝ)
      (0 : Fin 10 → ℝ)
      (!![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 4) (Fin 10) ℝ)
      (0 : Fin 4 → ℝ)
      (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) =
    Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (max P (Statlib.Imported.OneDimIntermediateManual.qplus j k a x)) (max N (Statlib.Imported.OneDimIntermediateManual.qminus j k a x)) x := by
    intro j k hk a Ibar P N x hP hN hI hx
    obtain ⟨-, hB, -, hD⟩ := statopia_math_node_3414639992_143d9355
    have hid := statopia_math_node_3148098113_e4fd0bbe
    have hIbar : Statlib.Imported.OneDimIntermediateManual.relu Ibar = Ibar := hB Ibar hI
    have hP0 : Statlib.Imported.OneDimIntermediateManual.relu P = P := hB P hP
    have hN0 : Statlib.Imported.OneDimIntermediateManual.relu N = N := hB N hN
    have hx0 : Statlib.Imported.OneDimIntermediateManual.relu x = x := hB x hx.1
    have hm1 : Statlib.Imported.OneDimIntermediateManual.relu (x - Statlib.Imported.OneDimIntermediateManual.mjk j k) - Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.mjk j k - x) = x - Statlib.Imported.OneDimIntermediateManual.mjk j k := (hD x (Statlib.Imported.OneDimIntermediateManual.mjk j k)).1
    have hm2 : Statlib.Imported.OneDimIntermediateManual.relu (x - Statlib.Imported.OneDimIntermediateManual.mjk j k) + Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.mjk j k - x) = |x - Statlib.Imported.OneDimIntermediateManual.mjk j k| := (hD x (Statlib.Imported.OneDimIntermediateManual.mjk j k)).2
    let V1 : Matrix (Fin 5) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1]
    let b1 : Fin 5 → ℝ := ![0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.mjk j k, Statlib.Imported.OneDimIntermediateManual.mjk j k]
    let R1 : Matrix (Fin 6) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.coeffPlus a, -Statlib.Imported.OneDimIntermediateManual.coeffPlus a; 0, 0, 0, -Statlib.Imported.OneDimIntermediateManual.coeffMinus a, -Statlib.Imported.OneDimIntermediateManual.coeffMinus a; 0, 0, 0, 1, -1]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, Statlib.Imported.OneDimIntermediateManual.coeffPlus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.coeffMinus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.mjk j k]
    let V2 : Matrix (Fin 10) (Fin 6) ℝ := !![1, 0, 0, 0, 0, 0;
           0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0, 0;
           0, -(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0, 0;
           0, (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0, 0;
           0, -(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0, 0;
           0, 0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0;
           0, 0, -(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0;
           0, 0, (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0;
           0, 0, -(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹, 0;
           0, 0, 0, 0, 0, 1]
    let b2 : Fin 10 → ℝ := 0
    let W2 : Matrix (Fin 4) (Fin 10) ℝ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
           0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0, 0, 0, 0;
           0, 0, 0, 0, 0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0;
           0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    let b3 : Fin 4 → ℝ := 0
    change Statlib.Imported.OneDimIntermediateManual.blockMap V1 b1 R1 c1 V2 b2 W2 b3 (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) =
      Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (max P (Statlib.Imported.OneDimIntermediateManual.qplus j k a x)) (max N (Statlib.Imported.OneDimIntermediateManual.qminus j k a x)) x
    unfold Statlib.Imported.OneDimIntermediateManual.blockMap
    have s1 : V1.mulVec (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) + b1 = ![Ibar, P, N, x - Statlib.Imported.OneDimIntermediateManual.mjk j k, Statlib.Imported.OneDimIntermediateManual.mjk j k - x] := by
      funext i
      fin_cases i <;>
        simp [V1, b1, Statlib.Imported.OneDimIntermediateManual.vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        ring
    have s2 : Statlib.Imported.OneDimIntermediateManual.reluVec ![Ibar, P, N, x - Statlib.Imported.OneDimIntermediateManual.mjk j k, Statlib.Imported.OneDimIntermediateManual.mjk j k - x] =
        ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, Statlib.Imported.OneDimIntermediateManual.relu P, Statlib.Imported.OneDimIntermediateManual.relu N, Statlib.Imported.OneDimIntermediateManual.relu (x - Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.mjk j k - x)] := by
      funext i
      fin_cases i <;> simp [Statlib.Imported.OneDimIntermediateManual.reluVec]
    have s3 : R1.mulVec ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, Statlib.Imported.OneDimIntermediateManual.relu P, Statlib.Imported.OneDimIntermediateManual.relu N, Statlib.Imported.OneDimIntermediateManual.relu (x - Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.mjk j k - x)] + c1 =
        ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, Statlib.Imported.OneDimIntermediateManual.relu P, Statlib.Imported.OneDimIntermediateManual.relu N, Statlib.Imported.OneDimIntermediateManual.qplus j k a x, Statlib.Imported.OneDimIntermediateManual.qminus j k a x, x] := by
      funext i
      fin_cases i
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
        have e2 : Statlib.Imported.OneDimIntermediateManual.qplus j k a x = Statlib.Imported.OneDimIntermediateManual.coeffPlus a * (Statlib.Imported.OneDimIntermediateManual.hj j / 2 - |x - Statlib.Imported.OneDimIntermediateManual.mjk j k|) := rfl
        rw [e2]
        linear_combination (-(Statlib.Imported.OneDimIntermediateManual.coeffPlus a)) * hm2
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
        have e2 : Statlib.Imported.OneDimIntermediateManual.qminus j k a x = Statlib.Imported.OneDimIntermediateManual.coeffMinus a * (Statlib.Imported.OneDimIntermediateManual.hj j / 2 - |x - Statlib.Imported.OneDimIntermediateManual.mjk j k|) := rfl
        rw [e2]
        linear_combination (-(Statlib.Imported.OneDimIntermediateManual.coeffMinus a)) * hm2
      · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
        linear_combination hm1
    have s4 : V2.mulVec ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, Statlib.Imported.OneDimIntermediateManual.relu P, Statlib.Imported.OneDimIntermediateManual.relu N, Statlib.Imported.OneDimIntermediateManual.qplus j k a x, Statlib.Imported.OneDimIntermediateManual.qminus j k a x, x] + b2 =
        ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, (Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2, -((Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2), (Statlib.Imported.OneDimIntermediateManual.relu P - Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.qplus j k a x - Statlib.Imported.OneDimIntermediateManual.relu P) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2, -((Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2), (Statlib.Imported.OneDimIntermediateManual.relu N - Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.qminus j k a x - Statlib.Imported.OneDimIntermediateManual.relu N) / Real.sqrt 2, x] := by
      funext i
      fin_cases i <;>
        simp [V2, b2, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        ring
    have s5 : Statlib.Imported.OneDimIntermediateManual.reluVec ![Statlib.Imported.OneDimIntermediateManual.relu Ibar, (Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2, -((Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2), (Statlib.Imported.OneDimIntermediateManual.relu P - Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.qplus j k a x - Statlib.Imported.OneDimIntermediateManual.relu P) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2, -((Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2), (Statlib.Imported.OneDimIntermediateManual.relu N - Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2, (Statlib.Imported.OneDimIntermediateManual.qminus j k a x - Statlib.Imported.OneDimIntermediateManual.relu N) / Real.sqrt 2, x] =
        ![Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.relu Ibar), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu (-((Statlib.Imported.OneDimIntermediateManual.relu P + Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2)), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.relu P - Statlib.Imported.OneDimIntermediateManual.qplus j k a x) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.qplus j k a x - Statlib.Imported.OneDimIntermediateManual.relu P) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu (-((Statlib.Imported.OneDimIntermediateManual.relu N + Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2)), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.relu N - Statlib.Imported.OneDimIntermediateManual.qminus j k a x) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu ((Statlib.Imported.OneDimIntermediateManual.qminus j k a x - Statlib.Imported.OneDimIntermediateManual.relu N) / Real.sqrt 2), Statlib.Imported.OneDimIntermediateManual.relu x] := by
      funext i
      fin_cases i <;> simp [Statlib.Imported.OneDimIntermediateManual.reluVec]
    rw [s1, s2, s3, s4, s5]
    have h0 : Statlib.Imported.OneDimIntermediateManual.relu (Statlib.Imported.OneDimIntermediateManual.relu Ibar) = Ibar := by simp [hIbar]
    rw [h0, hx0]
    funext i
    fin_cases i
    · simp [W2, b3, Statlib.Imported.OneDimIntermediateManual.vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · simp [W2, b3, Statlib.Imported.OneDimIntermediateManual.vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [hid P (Statlib.Imported.OneDimIntermediateManual.qplus j k a x), hP0]
      ring
    · simp [W2, b3, Statlib.Imported.OneDimIntermediateManual.vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [hid N (Statlib.Imported.OneDimIntermediateManual.qminus j k a x), hN0]
      ring
    · simp [W2, b3, Statlib.Imported.OneDimIntermediateManual.vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have statopia_math_node_2657459391_a23b5837 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ)
    (horth : ∀ i i' : ι, i ≠ i' → ∑ j : κ, A i j * A i' j = 0)
    (hrow : ∀ i : ι, Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1),
    Statlib.Imported.OneDimIntermediateManual.matOpNorm A ≤ 1 := by
    intro ι κ _ _ _ A horth hrow
    classical
    rw [Statlib.Imported.OneDimIntermediateManual.matOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
    rw [one_mul]
    have hmv : ∀ (M : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι), (M.mulVec v) i = ∑ j : κ, M i j * v j :=
      fun M v i => rfl
    have hrow' : ∀ i : ι, ∑ j : κ, A i j ^ 2 ≤ 1 := by
      intro i
      have hnn : (0:ℝ) ≤ ∑ j : κ, A i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))
      have hs := Real.sq_sqrt hnn
      have h2 : (0:ℝ) ≤ Real.sqrt (∑ j : κ, A i j ^ 2) := Real.sqrt_nonneg _
      have h1 : Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1 := hrow i
      have h3 : Real.sqrt (∑ j : κ, A i j ^ 2) * Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1 * 1 :=
        mul_le_mul h1 h1 h2 zero_le_one
      nlinarith [hs, h3]
    have hkey : ∀ W : κ → ℝ, ∑ i : ι, (∑ j : κ, A i j * W j) ^ 2 ≤ ∑ j : κ, W j ^ 2 := by
      intro W
      let C : ι → ℝ := fun i => ∑ j : κ, A i j * W j
      let Y : κ → ℝ := fun j => ∑ i : ι, A i j * C i
      have hC' : ∀ i : ι, C i = ∑ j : κ, A i j * W j := fun i => rfl
      have hY' : ∀ j : κ, Y j = ∑ i : ι, A i j * C i := fun j => rfl
      have hS : ∑ j : κ, W j * Y j = ∑ i : ι, C i ^ 2 := by
        have step : ∀ j : κ, W j * Y j = ∑ i : ι, C i * (A i j * W j) := by
          intro j
          rw [hY' j, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        calc ∑ j : κ, W j * Y j
            = ∑ j : κ, ∑ i : ι, C i * (A i j * W j) := Finset.sum_congr rfl (fun j _ => step j)
          _ = ∑ i : ι, ∑ j : κ, C i * (A i j * W j) := Finset.sum_comm
          _ = ∑ i : ι, C i ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.mul_sum, ← hC' i, pow_two]
      have hQ : ∑ j : κ, Y j ^ 2 = ∑ i : ι, C i ^ 2 * (∑ j : κ, A i j ^ 2) := by
        have hexp : ∀ j : κ, Y j ^ 2 = ∑ i : ι, ∑ i' : ι, (A i j * C i) * (A i' j * C i') := by
          intro j
          rw [hY' j, pow_two, Finset.sum_mul_sum]
        calc ∑ j : κ, Y j ^ 2
            = ∑ j : κ, ∑ i : ι, ∑ i' : ι, (A i j * C i) * (A i' j * C i') :=
                Finset.sum_congr rfl (fun j _ => hexp j)
          _ = ∑ i : ι, ∑ j : κ, ∑ i' : ι, (A i j * C i) * (A i' j * C i') := Finset.sum_comm
          _ = ∑ i : ι, ∑ i' : ι, ∑ j : κ, (A i j * C i) * (A i' j * C i') := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                exact Finset.sum_comm
          _ = ∑ i : ι, ∑ i' : ι, (C i * C i') * (∑ j : κ, A i j * A i' j) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                refine Finset.sum_congr rfl (fun i' _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ i : ι, C i ^ 2 * (∑ j : κ, A i j ^ 2) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_eq_single i]
                · simp only [pow_two]
                · intro i' _ hi'
                  rw [horth i i' (Ne.symm hi'), mul_zero]
                · intro hi
                  exact absurd (Finset.mem_univ i) hi
      have hb1 : ∑ j : κ, Y j ^ 2 ≤ ∑ i : ι, C i ^ 2 := by
        rw [hQ]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : (0:ℝ) ≤ ∑ j : κ, A i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))
        nlinarith [sq_nonneg (C i), hrow' i, h1]
      have hb2 : ∑ j : κ, W j * Y j ≤ (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
        have hterm : ∀ j : κ, W j * Y j ≤ (W j ^ 2 + Y j ^ 2) / 2 :=
          fun j => by nlinarith [sq_nonneg (W j - Y j)]
        calc ∑ j : κ, W j * Y j
            ≤ ∑ j : κ, (W j ^ 2 + Y j ^ 2) / 2 := Finset.sum_le_sum (fun j _ => hterm j)
          _ = (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
      have hfin : ∑ i : ι, C i ^ 2 ≤ (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
        rw [← hS]
        exact hb2
      have hconv : ∑ i : ι, C i ^ 2 = ∑ i : ι, (∑ j : κ, A i j * W j) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by rw [hC' i])
      rw [← hconv]
      linarith [hfin, hb1]
    have hnorm : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      calc ∑ i : ι, ((Matrix.toEuclideanLin (𝕜 := ℝ) A) w).ofLp i ^ 2
          = ∑ i : ι, (∑ j : κ, A i j * w.ofLp j) ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              simp only [Matrix.ofLp_toEuclideanLin_apply, hmv]
        _ ≤ ∑ j : κ, w.ofLp j ^ 2 := hkey w.ofLp
    have hmain : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ≤ ‖w‖ := by
      have h2 := Real.sqrt_le_sqrt hnorm
      have e1 : Real.sqrt (‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ^ 2) = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ :=
        Real.sqrt_sq (norm_nonneg _)
      have e2 : Real.sqrt (‖w‖ ^ 2) = ‖w‖ := Real.sqrt_sq (norm_nonneg _)
      rwa [e1, e2] at h2
    simpa using hmain
  have statopia_math_node_3488852931_acaf764c : ∀ (j k : ℕ) (a : ℝ),
    let V1 : Matrix (Fin 5) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1]
    let b1 : Fin 5 → ℝ := ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.mjk j k]
    0 ≤ Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (Statlib.Imported.OneDimIntermediateManual.startSet 4) V1 ∧
      Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (Statlib.Imported.OneDimIntermediateManual.startSet 4) V1 ≤ 1 := by
    classical
    intro j k a
    dsimp only
    set V : Matrix (Fin 5) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1] with hV
    set b : Fin 5 → ℝ := ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.mjk j k] with hb
    unfold Statlib.Imported.OneDimIntermediateManual.splitNorm
    have hsumκ : ∀ (g : {j : Fin 4 // j ∈ (Finset.univ : Finset (Fin 4))} → ℝ),
        (∑ j, g j) = ∑ j : Fin 4, g ⟨j, Finset.mem_univ j⟩ := by
      intro g
      have h1 : (∑ j : {j : Fin 4 // j ∈ (Finset.univ : Finset (Fin 4))}, g j)
          = ∑ j ∈ (Finset.univ : Finset (Fin 4)).attach, g j := by
        rw [Finset.attach_eq_univ]
      rw [h1]
      have h2 : (∑ j ∈ (Finset.univ : Finset (Fin 4)).attach, g j)
          = ∑ j ∈ (Finset.univ : Finset (Fin 4)).attach,
              (fun i : Fin 4 => g ⟨i, Finset.mem_univ i⟩) (j : Fin 4) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show g j = g ⟨j.1, Finset.mem_univ j.1⟩
        exact congrArg g (Subtype.ext rfl)
      rw [h2]
      exact Finset.sum_attach (Finset.univ : Finset (Fin 4))
        (fun i : Fin 4 => g ⟨i, Finset.mem_univ i⟩)
    have hstep : ∀ I ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet V b,
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (V.submatrix (fun i : {i // i ∈ I} => (i : Fin 5))
          (fun j : {j // j ∈ (Finset.univ : Finset (Fin 4))} => (j : Fin 4))) ≤ 1 := by
      intro I hI
      have hadm : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → (V i, b i) ≠ -(V i', b i') := by
        have h := hI
        simp only [Statlib.Imported.OneDimIntermediateManual.admissibleSet, Finset.mem_filter] at h
        exact h.2
      have heq34 : ((V 3, b 3) : (Fin 4 → ℝ) × ℝ) = -(V 4, b 4) := by
        apply Prod.ext
        · funext x
          fin_cases x <;> simp [hV]
        · simp [hV, hb]
      have heq43 : ((V 4, b 4) : (Fin 4 → ℝ) × ℝ) = -(V 3, b 3) := by
        rw [heq34]; simp
      refine statopia_math_node_2657459391_a23b5837 _ ?_ ?_
      · intro i i' hne
        obtain ⟨a, ha⟩ := i
        obtain ⟨a', ha'⟩ := i'
        have hne' : a ≠ a' := fun h => hne (Subtype.ext h)
        simp only [Matrix.submatrix_apply]
        simp only [hsumκ]
        by_cases h34 : (a = 3 ∧ a' = 4) ∨ (a = 4 ∧ a' = 3)
        · rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd heq34 (hadm 3 ha 4 ha' (by decide))
          · exact absurd heq43 (hadm 4 ha 3 ha' (by decide))
        · fin_cases a <;> fin_cases a'
          all_goals try norm_num at hne'
          all_goals try simp only [Fin.ext_iff] at h34
          all_goals try norm_num at h34
          all_goals norm_num [hV, Fin.sum_univ_succ]
      · intro i
        obtain ⟨a, ha⟩ := i
        simp only [Matrix.submatrix_apply]
        simp only [hsumκ]
        fin_cases a <;> simp [hV, Fin.sum_univ_succ]
    have hbridge : ∀ (s : Finset ℝ),
        (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) → 0 ≤ s.max.getD 0 ∧ s.max.getD 0 ≤ 1 := by
      intro s hs
      have hmem : ∀ {m : ℝ}, s.max = ↑m → m ∈ s := by
        intro m hm
        have h1 := Finset.max_mem_insert_bot_image_coe (s := s)
        rw [hm] at h1
        rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact absurd h2 (by simp)
        · rcases Finset.mem_image.mp h2 with ⟨x, hx, hx'⟩
          have hxm : x = m := by simpa using hx'
          subst hxm
          exact hx
      constructor
      · rcases hm : s.max with _ | m
        · exact le_refl (0 : ℝ)
        · exact (hs m (hmem hm)).1
      · rcases hm : s.max with _ | m
        · exact zero_le_one
        · exact (hs m (hmem hm)).2
  
    have hbound : ∀ x ∈ ((Statlib.Imported.OneDimIntermediateManual.admissibleSet V b).product (Statlib.Imported.OneDimIntermediateManual.startSet 4)).image (fun p =>
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (V.submatrix (fun (i : {i // i ∈ p.1}) => (i : Fin 5))
          (fun (j : {j // j ∈ p.2}) => (j : Fin 4)))), 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨I, J⟩, hp, hpx⟩
      rw [← hpx]
      rcases Finset.mem_product.mp hp with ⟨hI, hJ⟩
      simp only [Statlib.Imported.OneDimIntermediateManual.startSet, Finset.mem_singleton] at hJ
      subst hJ
      exact ⟨norm_nonneg _, hstep I hI⟩
    exact hbridge _ hbound
  have statopia_math_node_3020702434_45eda6f6 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (horth : ∀ j j' : κ, j ≠ j' → (∑ i : ι, C i j * C i j') = 0)
    (hnorm : ∀ j : κ, Real.sqrt (∑ i : ι, (C i j) ^ 2) ≤ γ),
    Statlib.Imported.OneDimIntermediateManual.matOpNorm C ≤ γ := by
    intro ι κ _ _ _ C γ hγ horth hnorm
    unfold Statlib.Imported.OneDimIntermediateManual.matOpNorm
    refine ContinuousLinearMap.opNorm_le_bound
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) C)) hγ ?_
    intro w
    show ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ≤ γ * ‖w‖
    let a : κ → ℝ := fun j => w.ofLp j
    have hmv : ∀ i : ι, ((Matrix.toEuclideanLin (𝕜 := ℝ) C) w).ofLp i = ∑ j : κ, C i j * a j := by
      intro i
      rw [Matrix.ofLp_toEuclideanLin_apply]
      rfl
    have hwn : ‖w‖ ^ 2 = ∑ j : κ, (a j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    have key3 : (∑ i : ι, (∑ j : κ, C i j * a j) ^ 2)
        = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
      calc ∑ i : ι, (∑ j : κ, C i j * a j) ^ 2
          = ∑ i : ι, ∑ j : κ, ∑ j' : κ, (C i j * a j) * (C i j' * a j') := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ j : κ, ∑ i : ι, ∑ j' : κ, (C i j * a j) * (C i j' * a j') :=
            Finset.sum_comm
        _ = ∑ j : κ, ∑ j' : κ, ∑ i : ι, (C i j * a j) * (C i j' * a j') := by
            refine Finset.sum_congr rfl ?_
            intro j _
            exact Finset.sum_comm
        _ = ∑ j : κ, ∑ j' : κ, (a j * a j') * (∑ i : ι, C i j * C i j') := by
            refine Finset.sum_congr rfl ?_
            intro j _
            refine Finset.sum_congr rfl ?_
            intro j' _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
        _ = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            have hsingle : (∑ j' : κ, (a j * a j') * (∑ i : ι, C i j * C i j'))
                = (a j * a j) * (∑ i : ι, C i j * C i j) := by
              apply Finset.sum_eq_single
              · intro j' _ hne
                rw [horth j j' hne.symm, mul_zero]
              · intro h
                exact absurd (Finset.mem_univ j) h
            have hsq : (∑ i : ι, C i j * C i j) = ∑ i : ι, (C i j) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [sq]
            rw [hsingle, hsq, sq]
    have hkey : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2
        = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : ι, ‖((Matrix.toEuclideanLin (𝕜 := ℝ) C) w).ofLp i‖ ^ 2
          = ∑ i : ι, (∑ j : κ, C i j * a j) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Real.norm_eq_abs, sq_abs, hmv i]
        _ = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := key3
    have hb : ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) ≤ γ ^ 2 * ∑ j : κ, (a j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      have hS : ∑ i : ι, (C i j) ^ 2 ≤ γ ^ 2 := by
        have hnn : 0 ≤ ∑ i : ι, (C i j) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (C i j))
        calc ∑ i : ι, (C i j) ^ 2
            = Real.sqrt (∑ i : ι, (C i j) ^ 2) * Real.sqrt (∑ i : ι, (C i j) ^ 2) := by
              rw [← sq, Real.sq_sqrt hnn]
          _ ≤ γ * γ := mul_self_le_mul_self (Real.sqrt_nonneg _) (hnorm j)
          _ = γ ^ 2 := by rw [sq]
      calc (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) ≤ (a j) ^ 2 * γ ^ 2 :=
            mul_le_mul_of_nonneg_left hS (sq_nonneg (a j))
        _ = γ ^ 2 * (a j) ^ 2 := by ring
    have hkeyle : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2 ≤ γ ^ 2 * ‖w‖ ^ 2 := by
      rw [hwn]
      exact hkey.trans_le hb
    have hsq2 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2 ≤ (γ * ‖w‖) ^ 2 := by
      rw [mul_pow]
      exact hkeyle
    calc ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖
        = Real.sqrt (‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((γ * ‖w‖) ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = γ * ‖w‖ := Real.sqrt_sq (mul_nonneg hγ (norm_nonneg _))
  have statopia_math_node_626511147_34be244a : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := Statlib.Imported.OneDimIntermediateManual.hj j
    let m : ℝ := Statlib.Imported.OneDimIntermediateManual.mjk j k
    let ap : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffPlus a
    let am : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffMinus a
    let V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
    let R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, -ap, -ap],
          ![0, 0, 0, -am, -am],
          ![0, 0, 0, 1, -1]]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, ap * h / 2, am * h / 2, m]
    let b2 : Fin 10 → ℝ := 0
    let beta : Fin 10 → ℝ := V2.mulVec c1 + b2
    ∀ T : Finset (Fin 10), T ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta →
      (¬ ((1 : Fin 10) ∈ T ∧ (2 : Fin 10) ∈ T) ∧
          ¬ ((3 : Fin 10) ∈ T ∧ (4 : Fin 10) ∈ T) ∧
          ¬ ((5 : Fin 10) ∈ T ∧ (6 : Fin 10) ∈ T) ∧
          ¬ ((7 : Fin 10) ∈ T ∧ (8 : Fin 10) ∈ T)) ∧
        (∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → (∑ l : Fin 6, V2 i l * V2 i' l) = 0) ∧
        (∀ i ∈ T, Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) = 1) := by
    intro j k a
    intro h m ap am V2 R1 c1 b2 beta
    intro T hT
    obtain ⟨-, hT⟩ := Finset.mem_filter.mp hT
    have h0 : V2 0 = ![1, 0, 0, 0, 0, 0] := rfl
    have h1 : V2 1 = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0] := rfl
    have h2 : V2 2 = ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0] := rfl
    have h3 : V2 3 = ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0] := rfl
    have h4 : V2 4 = ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0] := rfl
    have h5 : V2 5 = ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] := rfl
    have h6 : V2 6 = ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0] := rfl
    have h7 : V2 7 = ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0] := rfl
    have h8 : V2 8 = ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0] := rfl
    have h9 : V2 9 = ![0, 0, 0, 0, 0, 1] := rfl
    have hbeta : beta = V2.mulVec c1 + b2 := rfl
    have hb2 : b2 = 0 := rfl
    have hrow : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
        ∀ l' : Fin 5, (V2 * R1) i l' = - (V2 * R1) i' l' := by
      intro i i' hii l'
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by rw [hii l]; ring)
    have hbet : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
        beta i = - beta i' := by
      intro i i' hii
      rw [hbeta]
      simp only [hb2, Pi.add_apply, Pi.zero_apply, add_zero]
      simp only [Matrix.mulVec]
      show (∑ j : Fin 6, V2 i j * c1 j) = -(∑ j : Fin 6, V2 i' j * c1 j)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by rw [hii l]; ring)
    have p12 : ∀ l : Fin 6, V2 1 l = - V2 2 l := by
      intro l
      rw [h1, h2]
      fin_cases l <;> simp
    have p34 : ∀ l : Fin 6, V2 3 l = - V2 4 l := by
      intro l
      rw [h3, h4]
      fin_cases l <;> simp
    have p56 : ∀ l : Fin 6, V2 5 l = - V2 6 l := by
      intro l
      rw [h5, h6]
      fin_cases l <;> simp
    have p78 : ∀ l : Fin 6, V2 7 l = - V2 8 l := by
      intro l
      rw [h7, h8]
      fin_cases l <;> simp
    have pairEq : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
        ((V2 * R1) i, beta i) = - ((V2 * R1) i', beta i') := by
      intro i i' hii
      have hr : (V2 * R1) i = - ((V2 * R1) i') := funext (fun l' => hrow i i' hii l')
      have hb : beta i = - beta i' := hbet i i' hii
      rw [hr, hb]
      rfl
    have h12 : ¬ ((1 : Fin 10) ∈ T ∧ (2 : Fin 10) ∈ T) := by
      rintro ⟨ha, hb⟩
      exact (hT 1 ha 2 hb (by decide)) (pairEq 1 2 p12)
    have h34 : ¬ ((3 : Fin 10) ∈ T ∧ (4 : Fin 10) ∈ T) := by
      rintro ⟨ha, hb⟩
      exact (hT 3 ha 4 hb (by decide)) (pairEq 3 4 p34)
    have h56 : ¬ ((5 : Fin 10) ∈ T ∧ (6 : Fin 10) ∈ T) := by
      rintro ⟨ha, hb⟩
      exact (hT 5 ha 6 hb (by decide)) (pairEq 5 6 p56)
    have h78 : ¬ ((7 : Fin 10) ∈ T ∧ (8 : Fin 10) ∈ T) := by
      rintro ⟨ha, hb⟩
      exact (hT 7 ha 8 hb (by decide)) (pairEq 7 8 p78)
    have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      have hsn : (Real.sqrt 2) ≠ 0 := by positivity
      field_simp
      nlinarith [hs2]
    let gi : Fin 10 → Fin 6 := ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5]
    have hgi : gi = ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5] := rfl
    let Bs : Fin 6 → Fin 6 → ℝ :=
      !![1, 0, 0, 0, 0, 0;
        0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0;
        0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0;
        0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0;
        0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0;
        0, 0, 0, 0, 0, 1]
    let sg : Fin 10 → ℝ := ![1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
    have hsg : sg = ![1, 1, -1, 1, -1, 1, -1, 1, -1, 1] := rfl
    have hBs0 : Bs 0 = ![1, 0, 0, 0, 0, 0] := rfl
    have hBs1 : Bs 1 = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0] := rfl
    have hBs2 : Bs 2 = ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0] := rfl
    have hBs3 : Bs 3 = ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] := rfl
    have hBs4 : Bs 4 = ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0] := rfl
    have hBs5 : Bs 5 = ![0, 0, 0, 0, 0, 1] := rfl
    have hVA : ∀ (u : Fin 10) (l : Fin 6), V2 u l = sg u * Bs (gi u) l := by
      intro u l
      fin_cases u <;> fin_cases l <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsg, hgi,
          hBs0, hBs1, hBs2, hBs3, hBs4, hBs5] <;> ring
    have hBorth : ∀ (c : ℝ) (k k' : Fin 6),
        (∑ l : Fin 6, c * (Bs k l * Bs k' l)) = if k = k' then c else 0 := by
      intro c k k'
      rw [huniv]
      fin_cases k <;> fin_cases k' <;>
        simp [hBs0, hBs1, hBs2, hBs3, hBs4, hBs5, hsq]
      all_goals ring
    have hBsnorm : ∀ k : Fin 6, (∑ l : Fin 6, Bs k l * Bs k l) = 1 := by
      intro k
      have h := hBorth 1 k k
      simpa using h
    have hgsq : ∀ u : Fin 10, sg u * sg u = 1 := by
      intro u
      fin_cases u <;> simp [hsg]
    have hsign : ∀ (s x : ℝ), s * s = 1 → (s * x) * (s * x) = x * x := by
      intro s x h
      calc (s * x) * (s * x) = (s * s) * (x * x) := by ring
        _ = x * x := by rw [h, one_mul]
    have hnormsum : ∀ u : Fin 10, (∑ l : Fin 6, (V2 u l) ^ 2) = 1 := by
      intro u
      have hpp : ∀ l : Fin 6, (V2 u l) * (V2 u l) = Bs (gi u) l * Bs (gi u) l := by
        intro l
        rw [hVA u l]
        exact hsign (sg u) (Bs (gi u) l) (hgsq u)
      calc (∑ l : Fin 6, (V2 u l) ^ 2) = ∑ l : Fin 6, (V2 u l) * (V2 u l) := by
            apply Finset.sum_congr rfl
            intro l _
            ring
        _ = ∑ l : Fin 6, Bs (gi u) l * Bs (gi u) l := by
            apply Finset.sum_congr rfl
            intro l _
            exact hpp l
        _ = 1 := hBsnorm (gi u)
    have horth : ∀ a b : Fin 10, gi a ≠ gi b →
        (∑ l : Fin 6, V2 a l * V2 b l) = 0 := by
      intro a b hg
      have hstep : (∑ l : Fin 6, V2 a l * V2 b l)
          = ∑ l : Fin 6, (sg a * sg b) * (Bs (gi a) l * Bs (gi b) l) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hVA a l, hVA b l]
        ring
      rw [hstep, hBorth (sg a * sg b) (gi a) (gi b)]
      exact if_neg hg
    refine ⟨⟨h12, h34, h56, h78⟩, ?_, ?_⟩
    · intro i hi i' hi' hne
      have hpairs : ∀ a b : Fin 10, gi a = gi b → a ≠ b →
          (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
            (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨ (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 7) := by
        decide
      by_cases hgg : gi i = gi i'
      · have hpt : ∀ l : Fin 6, V2 i l = - V2 i' l := by
          rcases hpairs i i' hgg hne with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
            ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · subst e1; subst e2; exact p12
          · subst e1; subst e2; intro l; rw [p12 l]; ring
          · subst e1; subst e2; exact p34
          · subst e1; subst e2; intro l; rw [p34 l]; ring
          · subst e1; subst e2; exact p56
          · subst e1; subst e2; intro l; rw [p56 l]; ring
          · subst e1; subst e2; exact p78
          · subst e1; subst e2; intro l; rw [p78 l]; ring
        exact absurd (pairEq i i' hpt) (hT i hi i' hi' hne)
      · exact horth i i' hgg
    · intro i hi
      rw [hnormsum i]
      simpa using Real.sqrt_sq (show (0 : ℝ) ≤ 1 by norm_num)
  have statopia_math_node_1693713774_051f48f1 : ∀ {ι κ lam : Type}
    [Fintype ι] [Fintype κ] [Fintype lam] [DecidableEq κ] [DecidableEq lam]
    (X : Matrix ι κ ℝ) (Y : Matrix κ lam ℝ),
    Statlib.Imported.OneDimIntermediateManual.matOpNorm (X * Y) ≤ Statlib.Imported.OneDimIntermediateManual.matOpNorm X * Statlib.Imported.OneDimIntermediateManual.matOpNorm Y := by
    intro ι κ lam _ _ _ _ _ X Y
    show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y))‖
        ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) X)‖
          * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) Y)‖
    have hmul : Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y) =
        (Matrix.toEuclideanLin (𝕜 := ℝ) X).comp (Matrix.toEuclideanLin (𝕜 := ℝ) Y) := by
      ext v
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    have hcomp :
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y)) =
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) X)).comp
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) Y)) := by
      rw [hmul]
      ext v
      simp [LinearMap.comp_apply]
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have statopia_math_node_102804422_4263b883 : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := Statlib.Imported.OneDimIntermediateManual.hj j
    let m : ℝ := Statlib.Imported.OneDimIntermediateManual.mjk j k
    let ap : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffPlus a
    let am : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffMinus a
    let V1 : Matrix (Fin 5) (Fin 4) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0],
          ![0, 1, 0, 0],
          ![0, 0, 1, 0],
          ![0, 0, 0, 1],
          ![0, 0, 0, -1]]
    let b1 : Fin 5 → ℝ := ![0, 0, 0, -m, m]
    let R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, -ap, -ap],
          ![0, 0, 0, -am, -am],
          ![0, 0, 0, 1, -1]]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, ap * h / 2, am * h / 2, m]
    let V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
    let b2 : Fin 10 → ℝ := 0
    let beta : Fin 10 → ℝ := V2.mulVec c1 + b2
    let B : ℝ := Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta) (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (V2 * R1)
    0 ≤ B ∧ B ≤ Real.sqrt (1 + a ^ 2) := by
    intro j k a
    dsimp only
    set V1 : Matrix (Fin 5) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]]
      with hV1
    set b1 : Fin 5 → ℝ := ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.mjk j k] with hb1
    set R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
          ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.coeffPlus a), -(Statlib.Imported.OneDimIntermediateManual.coeffPlus a)],
          ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.coeffMinus a), -(Statlib.Imported.OneDimIntermediateManual.coeffMinus a)], ![0, 0, 0, 1, -1]]
      with hR1
    set c1 : Fin 6 → ℝ :=
      ![0, 0, 0, Statlib.Imported.OneDimIntermediateManual.coeffPlus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.coeffMinus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.mjk j k] with hc1
    set V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
      with hV2
    set b2 : Fin 10 → ℝ := 0 with hb2
    set beta : Fin 10 → ℝ := V2.mulVec c1 + b2 with hbeta
    have hnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
        (A : Matrix ι κ ℝ), 0 ≤ Statlib.Imported.OneDimIntermediateManual.matOpNorm A := by
      intro ι κ _ _ _ A
      unfold Statlib.Imported.OneDimIntermediateManual.matOpNorm
      exact norm_nonneg _
    have key_le : ∀ (s : Finset ℝ) (γ : ℝ), 0 ≤ γ → (∀ x ∈ s, x ≤ γ) → s.max.getD 0 ≤ γ := by
      intro s γ hγ hs
      have hmem := Finset.max_mem_insert_bot_image_coe s
      rcases Finset.mem_insert.mp hmem with hbot | himg
      · rw [hbot]
        simpa using hγ
      · obtain ⟨x, hxmem, hx⟩ := Finset.mem_image.mp himg
        rw [← hx]
        simpa using hs x hxmem
    have key_nn : ∀ (s : Finset ℝ), (∀ x ∈ s, 0 ≤ x) → 0 ≤ s.max.getD 0 := by
      intro s hs
      have hmem := Finset.max_mem_insert_bot_image_coe s
      rcases Finset.mem_insert.mp hmem with hbot | himg
      · rw [hbot]
        exact le_refl 0
      · obtain ⟨x, hxmem, hx⟩ := Finset.mem_image.mp himg
        rw [← hx]
        simpa using hs x hxmem
    have hγ0 : 0 ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_nonneg _
    have hrow : ∀ I : Finset (Fin 10), I ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta →
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l))
          ≤ 1 := by
      intro I hI
      have hs := statopia_math_node_626511147_34be244a j k a I hI
      refine statopia_math_node_2657459391_a23b5837
        (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)) ?_ ?_
      · rintro ⟨i, hi⟩ ⟨i', hi'⟩ hne
        show (∑ l : Fin 6, V2 i l * V2 i' l) = 0
        exact hs.2.1 i hi i' hi' (fun h => hne (Subtype.ext h))
      · rintro ⟨i, hi⟩
        have h1 : Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) = 1 := hs.2.2 i hi
        show Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) ≤ 1
        exact le_of_eq h1
    have hcol : ∀ J : Finset (Fin 5), J ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1 →
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)))
          ≤ Real.sqrt (1 + a ^ 2) := by
      intro J hJ
      have hnot : ¬ ((3 : Fin 5) ∈ J ∧ (4 : Fin 5) ∈ J) := by
        rintro ⟨h3, h4⟩
        have hadm : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → (V1 i, b1 i) ≠ -(V1 i', b1 i') := by
          have h := hJ
          simp only [Statlib.Imported.OneDimIntermediateManual.admissibleSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
            true_and] at h
          exact h
        have hV : V1 (3 : Fin 5) = -(V1 (4 : Fin 5)) := by
          funext l
          fin_cases l <;> simp [hV1, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_succ]
        have hb : b1 (3 : Fin 5) = -(b1 (4 : Fin 5)) := by
          simp [hb1, Matrix.cons_val_zero, Matrix.cons_val_succ]
        have hpair : (V1 (3 : Fin 5), b1 (3 : Fin 5)) = -(V1 (4 : Fin 5), b1 (4 : Fin 5)) := by
          rw [hV, hb]
          rfl
        exact absurd hpair (hadm 3 h3 4 h4 (by decide))
      refine statopia_math_node_3020702434_45eda6f6
        (R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)))
        (Real.sqrt (1 + a ^ 2)) (Real.sqrt_nonneg _) ?_ ?_
      · rintro ⟨j, Statlib.Imported.OneDimIntermediateManual.hj⟩ ⟨j', Statlib.Imported.OneDimIntermediateManual.hj'⟩ hne
        have hne' : j ≠ j' := fun h => hne (Subtype.ext h)
        show (∑ i : Fin 6, R1 i j * R1 i j') = 0
        fin_cases j
        · fin_cases j'
          · exact absurd rfl hne'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · fin_cases j'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · exact absurd rfl hne'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · fin_cases j'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · exact absurd rfl hne'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · fin_cases j'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · exact absurd rfl hne'
          · exact absurd Statlib.Imported.OneDimIntermediateManual.hj' (fun h4 => hnot ⟨Statlib.Imported.OneDimIntermediateManual.hj, h4⟩)
        · fin_cases j'
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          · exact absurd Statlib.Imported.OneDimIntermediateManual.hj (fun h4 => hnot ⟨Statlib.Imported.OneDimIntermediateManual.hj', h4⟩)
          · exact absurd rfl hne'
      · rintro ⟨j, Statlib.Imported.OneDimIntermediateManual.hj⟩
        show Real.sqrt (∑ i : Fin 6, (R1 i j) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
        fin_cases j
        · show Real.sqrt (∑ i : Fin 6, (R1 i (0 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
          refine Real.sqrt_le_sqrt ?_
          simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          nlinarith [sq_nonneg a]
        · show Real.sqrt (∑ i : Fin 6, (R1 i (1 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
          refine Real.sqrt_le_sqrt ?_
          simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          nlinarith [sq_nonneg a]
        · show Real.sqrt (∑ i : Fin 6, (R1 i (2 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
          refine Real.sqrt_le_sqrt ?_
          simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
          nlinarith [sq_nonneg a]
        · have hC := (statopia_math_node_3414639992_143d9355).2.2.1 a
          have hsum : (∑ i : Fin 6, (R1 i (3 : Fin 5)) ^ 2) = 1 + a ^ 2 := by
            simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_succ]
            nlinarith [hC.2.2.2.2]
          exact Real.sqrt_le_sqrt (le_of_eq hsum)
        · have hC := (statopia_math_node_3414639992_143d9355).2.2.1 a
          have hsum : (∑ i : Fin 6, (R1 i (4 : Fin 5)) ^ 2) = 1 + a ^ 2 := by
            simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_succ]
            nlinarith [hC.2.2.2.2]
          exact Real.sqrt_le_sqrt (le_of_eq hsum)
    have hfam : ∀ p ∈ (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta).product (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1),
        Statlib.Imported.OneDimIntermediateManual.matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
          (fun j : {j // j ∈ p.2} => (j : Fin 5))) ≤ Real.sqrt (1 + a ^ 2) := by
      rintro ⟨I, J⟩ hp
      obtain ⟨hI, hJ⟩ : I ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta ∧ J ∈ Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1 := by
        simpa using hp
      have hfac : (V2 * R1).submatrix (fun i : {i // i ∈ I} => (i : Fin 10))
          (fun j : {j // j ∈ J} => (j : Fin 5))
          = V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)
            * R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)) := by
        ext i j
        simp [Matrix.mul_apply, Matrix.submatrix]
      calc Statlib.Imported.OneDimIntermediateManual.matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ I} => (i : Fin 10))
            (fun j : {j // j ∈ J} => (j : Fin 5)))
          = Statlib.Imported.OneDimIntermediateManual.matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)
              * R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5))) := by
            rw [hfac]
        _ ≤ Statlib.Imported.OneDimIntermediateManual.matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l))
              * Statlib.Imported.OneDimIntermediateManual.matOpNorm (R1.submatrix (fun l : Fin 6 => l)
                (fun j : {j // j ∈ J} => (j : Fin 5))) :=
            statopia_math_node_1693713774_051f48f1 _ _
        _ ≤ 1 * Real.sqrt (1 + a ^ 2) :=
            mul_le_mul (hrow I hI) (hcol J hJ) (hnn _) zero_le_one
        _ = Real.sqrt (1 + a ^ 2) := by rw [one_mul]
    have himg_le : ∀ x ∈ ((Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta).product (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1)).image
        (fun p => Statlib.Imported.OneDimIntermediateManual.matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
          (fun j : {j // j ∈ p.2} => (j : Fin 5)))), x ≤ Real.sqrt (1 + a ^ 2) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hfam p hp
    have himg_nn : ∀ x ∈ ((Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta).product (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1)).image
        (fun p => Statlib.Imported.OneDimIntermediateManual.matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
          (fun j : {j // j ∈ p.2} => (j : Fin 5)))), 0 ≤ x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hnn _
    exact ⟨key_nn _ himg_nn, key_le _ _ hγ0 himg_le⟩
  have statopia_math_node_1025770424_ca4d514c : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := Statlib.Imported.OneDimIntermediateManual.hj j
    let m : ℝ := Statlib.Imported.OneDimIntermediateManual.mjk j k
    let ap : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffPlus a
    let am : ℝ := Statlib.Imported.OneDimIntermediateManual.coeffMinus a
    let R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, -ap, -ap],
          ![0, 0, 0, -am, -am],
          ![0, 0, 0, 1, -1]]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, ap * h / 2, am * h / 2, m]
    let V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
    let b2 : Fin 10 → ℝ := 0
    let beta : Fin 10 → ℝ := V2.mulVec c1 + b2
    let W2 : Matrix (Fin 4) (Fin 10) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
            0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
            1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
    0 ≤ Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.endSet 4) (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta) W2 ∧
      Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.endSet 4) (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2 * R1) beta) W2 ≤ 1 := by
    intro j k a
    simp only [Statlib.Imported.OneDimIntermediateManual.splitNorm, Statlib.Imported.OneDimIntermediateManual.endSet]
    have key_norm : ∀ (J : Finset (Fin 10)),
        ¬ ((1 : Fin 10) ∈ J ∧ (2 : Fin 10) ∈ J) → ¬ ((3 : Fin 10) ∈ J ∧ (4 : Fin 10) ∈ J) →
        ¬ ((5 : Fin 10) ∈ J ∧ (6 : Fin 10) ∈ J) → ¬ ((7 : Fin 10) ∈ J ∧ (8 : Fin 10) ∈ J) →
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (((Matrix.of
          ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
              0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
              1 / Real.sqrt 2, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]])).submatrix
            (fun i : {i : Fin 4 // i ∈ Finset.univ} => (i : Fin 4))
            (fun j : {j : Fin 10 // j ∈ J} => (j : Fin 10))) ≤ 1 := by
      intro J h1 h2 h3 h4
      refine statopia_math_node_2657459391_a23b5837 _ ?_ ?_
      · intro i i' hne
        apply Finset.sum_eq_zero
        intro j _
        obtain ⟨a, ha⟩ := i
        obtain ⟨b, hb⟩ := i'
        obtain ⟨c, hc⟩ := j
        have hab : a ≠ b := fun h => hne (Subtype.ext h)
        simp only [Matrix.submatrix_apply]
        fin_cases a <;> fin_cases b <;> first
          | (exfalso; exact hab rfl)
          | (fin_cases c <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
              Matrix.head_cons])
      · intro i
        set W : Matrix (Fin 4) (Fin 10) ℝ := Matrix.of
          ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
              0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
              1 / Real.sqrt 2, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]] with hW
        have hconv : ∀ (g : Fin 10 → ℝ),
            (∑ j : {j : Fin 10 // j ∈ J}, g ↑j) = ∑ j ∈ J, g j := by
          intro g
          rw [Finset.univ_eq_attach J]
          exact Finset.sum_attach J g
        have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
        have hrow_bound : ∀ (r : Fin 4),
            ¬ ((1 : Fin 10) ∈ J ∧ (2 : Fin 10) ∈ J) → ¬ ((3 : Fin 10) ∈ J ∧ (4 : Fin 10) ∈ J) →
            ¬ ((5 : Fin 10) ∈ J ∧ (6 : Fin 10) ∈ J) → ¬ ((7 : Fin 10) ∈ J ∧ (8 : Fin 10) ∈ J) →
            (∑ j ∈ J, (W r j) ^ 2) ≤ 1 := by
          intro r h1' h2' h3' h4'
          fin_cases r
          · change (∑ j ∈ J, (W (0 : Fin 4) j) ^ 2) ≤ 1
            have hpt : ∀ j : Fin 10, (W (0 : Fin 4) j) ^ 2 = if (0 : Fin 10) = j then 1 else 0 := by
              intro j
              fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero]
            rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
            have hb : (∑ j ∈ J, (if (0 : Fin 10) = j then (1:ℝ) else 0))
                = if (0 : Fin 10) ∈ J then 1 else 0 := by
              simpa using Finset.sum_boole_mul J (fun _ => (1:ℝ)) (0 : Fin 10)
            rw [hb]
            by_cases h0 : (0 : Fin 10) ∈ J <;> simp [h0]
          · change (∑ j ∈ J, (W (1 : Fin 4) j) ^ 2) ≤ 1
            have hpt : ∀ j : Fin 10, (W (1 : Fin 4) j) ^ 2
                = (1/2) * (if j ∈ ({1,2} : Finset (Fin 10)) then 1 else 0)
                  + (1/2) * (if j ∈ ({3,4} : Finset (Fin 10)) then 1 else 0) := by
              intro j
              fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_succ, Matrix.head_cons, hsq]
            rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
            rw [Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_boole, Finset.sum_boole]
            have hc12 : (J.filter (fun j => j ∈ ({1,2} : Finset (Fin 10)))).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
              obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
              · rw [ha, hb]
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h1' ⟨haJ, hbJ⟩
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h1' ⟨hbJ, haJ⟩
              · rw [ha, hb]
            have hc34 : (J.filter (fun j => j ∈ ({3,4} : Finset (Fin 10)))).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
              obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
              · rw [ha, hb]
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h2' ⟨haJ, hbJ⟩
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h2' ⟨hbJ, haJ⟩
              · rw [ha, hb]
            have h12 : ((J.filter (fun j => j ∈ ({1,2} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
              exact_mod_cast hc12
            have h34 : ((J.filter (fun j => j ∈ ({3,4} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
              exact_mod_cast hc34
            nlinarith [h12, h34]
          · change (∑ j ∈ J, (W (2 : Fin 4) j) ^ 2) ≤ 1
            have hpt : ∀ j : Fin 10, (W (2 : Fin 4) j) ^ 2
                = (1/2) * (if j ∈ ({5,6} : Finset (Fin 10)) then 1 else 0)
                  + (1/2) * (if j ∈ ({7,8} : Finset (Fin 10)) then 1 else 0) := by
              intro j
              fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_succ, Matrix.head_cons, hsq]
            rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
            rw [Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_boole, Finset.sum_boole]
            have hc56 : (J.filter (fun j => j ∈ ({5,6} : Finset (Fin 10)))).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
              obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
              · rw [ha, hb]
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h3' ⟨haJ, hbJ⟩
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h3' ⟨hbJ, haJ⟩
              · rw [ha, hb]
            have hc78 : (J.filter (fun j => j ∈ ({7,8} : Finset (Fin 10)))).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
              obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
              · rw [ha, hb]
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h4' ⟨haJ, hbJ⟩
              · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h4' ⟨hbJ, haJ⟩
              · rw [ha, hb]
            have h56 : ((J.filter (fun j => j ∈ ({5,6} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
              exact_mod_cast hc56
            have h78 : ((J.filter (fun j => j ∈ ({7,8} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
              exact_mod_cast hc78
            nlinarith [h56, h78]
          · change (∑ j ∈ J, (W (3 : Fin 4) j) ^ 2) ≤ 1
            have hpt : ∀ j : Fin 10, (W (3 : Fin 4) j) ^ 2 = if (9 : Fin 10) = j then 1 else 0 := by
              intro j
              fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero]
            rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
            have hb : (∑ j ∈ J, (if (9 : Fin 10) = j then (1:ℝ) else 0))
                = if (9 : Fin 10) ∈ J then 1 else 0 := by
              simpa using Finset.sum_boole_mul J (fun _ => (1:ℝ)) (9 : Fin 10)
            rw [hb]
            by_cases h9 : (9 : Fin 10) ∈ J <;> simp [h9]
        simp only [Matrix.submatrix_apply]
        rw [hconv (fun b => (W (↑i) b) ^ 2)]
        have hb := hrow_bound (↑i) h1 h2 h3 h4
        have hX0 : 0 ≤ ∑ j ∈ J, (W (↑i) j) ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg (W (↑i) j))
        nlinarith [Real.sq_sqrt hX0, Real.sqrt_nonneg (∑ j ∈ J, (W (↑i) j) ^ 2), hb]
    have max_getD_le : ∀ (s : Finset ℝ), (∀ y ∈ s, y ≤ 1) → s.max.getD 0 ≤ 1 := by
      intro s h1
      classical
      have hmem := Finset.max_mem_insert_bot_image_coe s
      rw [Finset.mem_insert] at hmem
      rcases hmem with hbot | himg
      · rw [hbot]; exact zero_le_one
      · rw [Finset.mem_image] at himg
        obtain ⟨y, hy, hyeq⟩ := himg
        rw [← hyeq]
        exact h1 y hy
    have max_getD_nonneg : ∀ (s : Finset ℝ), (∀ y ∈ s, 0 ≤ y) → 0 ≤ s.max.getD 0 := by
      intro s h0
      classical
      have hmem := Finset.max_mem_insert_bot_image_coe s
      rw [Finset.mem_insert] at hmem
      rcases hmem with hbot | himg
      · rw [hbot]; exact le_refl 0
      · rw [Finset.mem_image] at himg
        obtain ⟨y, hy, hyeq⟩ := himg
        rw [← hyeq]
        exact h0 y hy
    refine ⟨?_, ?_⟩
    · refine max_getD_nonneg _ ?_
      intro y hy
      obtain ⟨p, hp, hfeq⟩ := Finset.mem_image.mp hy
      rw [← hfeq]
      exact norm_nonneg _
    · refine max_getD_le _ ?_
      intro y hy
      obtain ⟨⟨I, Jv⟩, hp, hfeq⟩ := Finset.mem_image.mp hy
      rw [← hfeq]
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hI : I = Finset.univ := Finset.mem_singleton.mp hp1
      subst hI
      obtain ⟨h1, h2, h3, h4⟩ := (statopia_math_node_626511147_34be244a j k a Jv hp2).1
      exact key_norm Jv h1 h2 h3 h4
  intro j k hk a
  have key : ∀ A B C s : ℝ, 0 ≤ A → A ≤ 1 → 0 ≤ B → B ≤ s → 0 ≤ C → C ≤ 1 → 0 ≤ s →
      A * B * C ≤ s := by
    intro A B C s hA0 hA1 hB0 hB1 hC0 hC1 hs
    have h1 : A * B * C ≤ 1 * B * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hB0) hC0
    have h2 : B * C ≤ s * C := mul_le_mul_of_nonneg_right hB1 hC0
    have h3 : s * C ≤ s * 1 := mul_le_mul_of_nonneg_left hC1 hs
    calc A * B * C ≤ 1 * B * C := h1
      _ = B * C := by ring
      _ ≤ s * C := h2
      _ ≤ s * 1 := h3
      _ = s := by ring
  refine ⟨(Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 0, 0, -1]] : Matrix (Fin 5) (Fin 4) ℝ),
    (![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.mjk j k), Statlib.Imported.OneDimIntermediateManual.mjk j k] : Fin 5 → ℝ),
    (Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.coeffPlus a), -(Statlib.Imported.OneDimIntermediateManual.coeffPlus a)],
      ![0, 0, 0, -(Statlib.Imported.OneDimIntermediateManual.coeffMinus a), -(Statlib.Imported.OneDimIntermediateManual.coeffMinus a)],
      ![0, 0, 0, 1, -1]] : Matrix (Fin 6) (Fin 5) ℝ),
    (![0, 0, 0, Statlib.Imported.OneDimIntermediateManual.coeffPlus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.coeffMinus a * Statlib.Imported.OneDimIntermediateManual.hj j / 2, Statlib.Imported.OneDimIntermediateManual.mjk j k] : Fin 6 → ℝ),
    (Matrix.of ![![1, 0, 0, 0, 0, 0],
      ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
      ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
      ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
      ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
      ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
      ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
      ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
      ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
      ![0, 0, 0, 0, 0, 1]] : Matrix (Fin 10) (Fin 6) ℝ),
    (0 : Fin 10 → ℝ),
    (Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
        1 / Real.sqrt 2, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]] : Matrix (Fin 4) (Fin 10) ℝ),
    (0 : Fin 4 → ℝ), ?_, ?_⟩
  · obtain ⟨hA0, hA1⟩ := statopia_math_node_3488852931_acaf764c j k a
    obtain ⟨hB0, hB1⟩ := statopia_math_node_102804422_4263b883 j k a
    obtain ⟨hC0, hC1⟩ := statopia_math_node_1025770424_ca4d514c j k a
    unfold Statlib.Imported.OneDimIntermediateManual.blockRho
    exact key _ _ _ _ hA0 hA1 hB0 hB1 hC0 hC1 (Real.sqrt_nonneg (1 + a ^ 2))
  · intro Ibar P N x hP hN hI hx
    simp only [one_div]
    exact statopia_math_node_2728361849_1a6414bf j k hk a Ibar P N x hP hN hI hx
  /- @proof-region region.native.InterOne.MaxBlock end -/
end
end Statlib.Imported

