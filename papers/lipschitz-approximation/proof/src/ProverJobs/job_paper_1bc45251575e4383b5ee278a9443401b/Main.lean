import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

theorem paper_1bc45251575e4383b5ee278a9443401b (j k : ℕ) (hk : k < Kj j) (a : ℝ) :
    ∃ (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
      (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
      (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
      (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ),
      blockRho V1 b1 R1 c1 V2 b2 W2 ≤ Real.sqrt (1 + a ^ 2) ∧
        ∀ (Ibar P N x : ℝ), 0 ≤ P → 0 ≤ N → 0 ≤ Ibar → x ∈ Set.Icc (0 : ℝ) 1 →
          blockMap V1 b1 R1 c1 V2 b2 W2 b3 (vec4 Ibar P N x) =
            vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x
:= by
  /- @proof-region region.root.eb9f4e9f8563 begin -/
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
    (![0, 0, 0, -(mjk j k), mjk j k] : Fin 5 → ℝ),
    (Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, -(coeffPlus a), -(coeffPlus a)],
      ![0, 0, 0, -(coeffMinus a), -(coeffMinus a)],
      ![0, 0, 0, 1, -1]] : Matrix (Fin 6) (Fin 5) ℝ),
    (![0, 0, 0, coeffPlus a * hj j / 2, coeffMinus a * hj j / 2, mjk j k] : Fin 6 → ℝ),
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
    unfold blockRho
    exact key _ _ _ _ hA0 hA1 hB0 hB1 hC0 hC1 (Real.sqrt_nonneg (1 + a ^ 2))
  · intro Ibar P N x hP hN hI hx
    simp only [one_div]
    exact statopia_math_node_2728361849_1a6414bf j k hk a Ibar P N x hP hN hI hx
  /- @proof-region region.root.eb9f4e9f8563 end -/

end Statlib.Imported

