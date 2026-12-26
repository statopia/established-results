import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (∀ (p : ℕ) (alpha : ℝ) (halpha : 0 < alpha) (s : ℕ) (hs : 1 ≤ s)
    (v : Fin p → ℝ)
    (hv : ‖v‖ ≤ alpha ∧ ∑ i : Fin p, |v i| ≤ (s : ℝ) * alpha),
    (∃ (N : ℕ) (lam_i : Fin N → ℝ) (u : Fin N → Fin p → ℝ),
        0 < N ∧
        (∀ i : Fin N, 0 ≤ lam_i i) ∧
        (∑ i : Fin N, lam_i i = 1) ∧
        (∀ i : Fin N,
          Statlib.Imported.supportCard (u i) ≤ s ∧
          (∀ j : Fin p, u i j ≠ 0 → v j ≠ 0) ∧
          (∑ j : Fin p, |u i j| = ∑ j : Fin p, |v j|) ∧
          ‖u i‖ ≤ alpha) ∧
        v = ∑ i : Fin N, lam_i i • u i) ∧
      ((∃ (N : ℕ) (lam_i : Fin N → ℝ) (u : Fin N → Fin p → ℝ),
          0 < N ∧
          (∀ i : Fin N, 0 ≤ lam_i i) ∧
          (∑ i : Fin N, lam_i i = 1) ∧
          (∀ i : Fin N,
            Statlib.Imported.supportCard (u i) ≤ s ∧
            (∀ j : Fin p, u i j ≠ 0 → v j ≠ 0) ∧
            (∑ j : Fin p, |u i j| = ∑ j : Fin p, |v j|) ∧
            ‖u i‖ ≤ alpha) ∧
          v = ∑ i : Fin N, lam_i i • u i) →
        ‖v‖ ≤ alpha ∧ ∑ i : Fin p, |v i| ≤ (s : ℝ) * alpha))
axiom ext_cai_t_t_and_zhang_a_2014_sparse_representation_4e38c0b2 : (∀ (p : ℕ) (alpha : ℝ) (halpha : 0 < alpha) (s : ℕ) (hs : 1 ≤ s)
    (v : Fin p → ℝ)
    (hv : ‖v‖ ≤ alpha ∧ ∑ i : Fin p, |v i| ≤ (s : ℝ) * alpha),
    (∃ (N : ℕ) (lam_i : Fin N → ℝ) (u : Fin N → Fin p → ℝ),
        0 < N ∧
        (∀ i : Fin N, 0 ≤ lam_i i) ∧
        (∑ i : Fin N, lam_i i = 1) ∧
        (∀ i : Fin N,
          Statlib.Imported.supportCard (u i) ≤ s ∧
          (∀ j : Fin p, u i j ≠ 0 → v j ≠ 0) ∧
          (∑ j : Fin p, |u i j| = ∑ j : Fin p, |v j|) ∧
          ‖u i‖ ≤ alpha) ∧
        v = ∑ i : Fin N, lam_i i • u i) ∧
      ((∃ (N : ℕ) (lam_i : Fin N → ℝ) (u : Fin N → Fin p → ℝ),
          0 < N ∧
          (∀ i : Fin N, 0 ≤ lam_i i) ∧
          (∑ i : Fin N, lam_i i = 1) ∧
          (∀ i : Fin N,
            Statlib.Imported.supportCard (u i) ≤ s ∧
            (∀ j : Fin p, u i j ≠ 0 → v j ≠ 0) ∧
            (∑ j : Fin p, |u i j| = ∑ j : Fin p, |v j|) ∧
            ‖u i‖ ≤ alpha) ∧
          v = ∑ i : Fin N, lam_i i • u i) →
        ‖v‖ ≤ alpha ∧ ∑ i : Fin p, |v i| ≤ (s : ℝ) * alpha))

