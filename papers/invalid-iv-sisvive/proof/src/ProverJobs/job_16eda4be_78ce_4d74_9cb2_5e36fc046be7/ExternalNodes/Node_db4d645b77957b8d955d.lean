import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base

namespace PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (∀ {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (s : ℕ) (hsPos : 1 ≤ s) (hsLe : s ≤ p) (u v : Fin p → ℝ)
    (hDisj : Disjoint (Statlib.Imported.sisVIVESupport u)
      (Statlib.Imported.sisVIVESupport v))
    (hu : (Statlib.Imported.sisVIVESupport u).card ≤ s)
    (theta : ℝ)
    (hTheta : IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x y : Fin p → ℝ,
      (Statlib.Imported.sisVIVESupport x).card ≤ s →
      (Statlib.Imported.sisVIVESupport y).card ≤ s →
      Disjoint (Statlib.Imported.sisVIVESupport x) (Statlib.Imported.sisVIVESupport y) →
      |dotProduct (M.mulVec x) (M.mulVec y)| ≤
        c * Statlib.Imported.sisVIVEL2 x * Statlib.Imported.sisVIVEL2 y} theta),
    |dotProduct (M.mulVec u) (M.mulVec v)| ≤
      theta * Statlib.Imported.sisVIVEL2 u * Real.sqrt (s : ℝ) *
        max ‖v‖ (Statlib.Imported.sisVIVEL1 v / (s : ℝ)))
axiom ext_lemma_5_1_of_cai_and_zhang_2013_db4d645b : (∀ {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (s : ℕ) (hsPos : 1 ≤ s) (hsLe : s ≤ p) (u v : Fin p → ℝ)
    (hDisj : Disjoint (Statlib.Imported.sisVIVESupport u)
      (Statlib.Imported.sisVIVESupport v))
    (hu : (Statlib.Imported.sisVIVESupport u).card ≤ s)
    (theta : ℝ)
    (hTheta : IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x y : Fin p → ℝ,
      (Statlib.Imported.sisVIVESupport x).card ≤ s →
      (Statlib.Imported.sisVIVESupport y).card ≤ s →
      Disjoint (Statlib.Imported.sisVIVESupport x) (Statlib.Imported.sisVIVESupport y) →
      |dotProduct (M.mulVec x) (M.mulVec y)| ≤
        c * Statlib.Imported.sisVIVEL2 x * Statlib.Imported.sisVIVEL2 y} theta),
    |dotProduct (M.mulVec u) (M.mulVec v)| ≤
      theta * Statlib.Imported.sisVIVEL2 u * Real.sqrt (s : ℝ) *
        max ‖v‖ (Statlib.Imported.sisVIVEL1 v / (s : ℝ)))

