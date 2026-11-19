import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_3148098113_e4fd0bbe_8202d200
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_3414639992_143d9355_bdd07965

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_2728361849_1a6414bf : ∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ)
    (Ibar P N x : ℝ) (hP : 0 ≤ P) (hN : 0 ≤ N) (hI : 0 ≤ Ibar)
    (hx : x ∈ Set.Icc (0 : ℝ) 1),
    blockMap
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1] : Matrix (Fin 5) (Fin 4) ℝ)
      (![0, 0, 0, -mjk j k, mjk j k] : Fin 5 → ℝ)
      (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -coeffPlus a, -coeffPlus a; 0, 0, 0, -coeffMinus a, -coeffMinus a; 0, 0, 0, 1, -1] : Matrix (Fin 6) (Fin 5) ℝ)
      (![0, 0, 0, coeffPlus a * hj j / 2, coeffMinus a * hj j / 2, mjk j k] : Fin 6 → ℝ)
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
      (vec4 Ibar P N x) =
    vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x := by
  /- @proof-region region.target-node.session.5109c634f561a2a8 begin -/
  intro j k hk a Ibar P N x hP hN hI hx
  obtain ⟨-, hB, -, hD⟩ := statopia_math_node_3414639992_143d9355
  have hid := statopia_math_node_3148098113_e4fd0bbe
  have hIbar : relu Ibar = Ibar := hB Ibar hI
  have hP0 : relu P = P := hB P hP
  have hN0 : relu N = N := hB N hN
  have hx0 : relu x = x := hB x hx.1
  have hm1 : relu (x - mjk j k) - relu (mjk j k - x) = x - mjk j k := (hD x (mjk j k)).1
  have hm2 : relu (x - mjk j k) + relu (mjk j k - x) = |x - mjk j k| := (hD x (mjk j k)).2
  let V1 : Matrix (Fin 5) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1]
  let b1 : Fin 5 → ℝ := ![0, 0, 0, -mjk j k, mjk j k]
  let R1 : Matrix (Fin 6) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -coeffPlus a, -coeffPlus a; 0, 0, 0, -coeffMinus a, -coeffMinus a; 0, 0, 0, 1, -1]
  let c1 : Fin 6 → ℝ := ![0, 0, 0, coeffPlus a * hj j / 2, coeffMinus a * hj j / 2, mjk j k]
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
  change blockMap V1 b1 R1 c1 V2 b2 W2 b3 (vec4 Ibar P N x) =
    vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x
  unfold blockMap
  have s1 : V1.mulVec (vec4 Ibar P N x) + b1 = ![Ibar, P, N, x - mjk j k, mjk j k - x] := by
    funext i
    fin_cases i <;>
      simp [V1, b1, vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      ring
  have s2 : reluVec ![Ibar, P, N, x - mjk j k, mjk j k - x] =
      ![relu Ibar, relu P, relu N, relu (x - mjk j k), relu (mjk j k - x)] := by
    funext i
    fin_cases i <;> simp [reluVec]
  have s3 : R1.mulVec ![relu Ibar, relu P, relu N, relu (x - mjk j k), relu (mjk j k - x)] + c1 =
      ![relu Ibar, relu P, relu N, qplus j k a x, qminus j k a x, x] := by
    funext i
    fin_cases i
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      have e2 : qplus j k a x = coeffPlus a * (hj j / 2 - |x - mjk j k|) := rfl
      rw [e2]
      linear_combination (-(coeffPlus a)) * hm2
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      have e2 : qminus j k a x = coeffMinus a * (hj j / 2 - |x - mjk j k|) := rfl
      rw [e2]
      linear_combination (-(coeffMinus a)) * hm2
    · simp [R1, c1, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination hm1
  have s4 : V2.mulVec ![relu Ibar, relu P, relu N, qplus j k a x, qminus j k a x, x] + b2 =
      ![relu Ibar, (relu P + qplus j k a x) / Real.sqrt 2, -((relu P + qplus j k a x) / Real.sqrt 2), (relu P - qplus j k a x) / Real.sqrt 2, (qplus j k a x - relu P) / Real.sqrt 2, (relu N + qminus j k a x) / Real.sqrt 2, -((relu N + qminus j k a x) / Real.sqrt 2), (relu N - qminus j k a x) / Real.sqrt 2, (qminus j k a x - relu N) / Real.sqrt 2, x] := by
    funext i
    fin_cases i <;>
      simp [V2, b2, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      ring
  have s5 : reluVec ![relu Ibar, (relu P + qplus j k a x) / Real.sqrt 2, -((relu P + qplus j k a x) / Real.sqrt 2), (relu P - qplus j k a x) / Real.sqrt 2, (qplus j k a x - relu P) / Real.sqrt 2, (relu N + qminus j k a x) / Real.sqrt 2, -((relu N + qminus j k a x) / Real.sqrt 2), (relu N - qminus j k a x) / Real.sqrt 2, (qminus j k a x - relu N) / Real.sqrt 2, x] =
      ![relu (relu Ibar), relu ((relu P + qplus j k a x) / Real.sqrt 2), relu (-((relu P + qplus j k a x) / Real.sqrt 2)), relu ((relu P - qplus j k a x) / Real.sqrt 2), relu ((qplus j k a x - relu P) / Real.sqrt 2), relu ((relu N + qminus j k a x) / Real.sqrt 2), relu (-((relu N + qminus j k a x) / Real.sqrt 2)), relu ((relu N - qminus j k a x) / Real.sqrt 2), relu ((qminus j k a x - relu N) / Real.sqrt 2), relu x] := by
    funext i
    fin_cases i <;> simp [reluVec]
  rw [s1, s2, s3, s4, s5]
  have h0 : relu (relu Ibar) = Ibar := by simp [hIbar]
  rw [h0, hx0]
  funext i
  fin_cases i
  · simp [W2, b3, vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · simp [W2, b3, vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [hid P (qplus j k a x), hP0]
    ring
  · simp [W2, b3, vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [hid N (qminus j k a x), hN0]
    ring
  · simp [W2, b3, vec4, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  /- @proof-region region.target-node.session.5109c634f561a2a8 end -/

end Statlib.Imported

