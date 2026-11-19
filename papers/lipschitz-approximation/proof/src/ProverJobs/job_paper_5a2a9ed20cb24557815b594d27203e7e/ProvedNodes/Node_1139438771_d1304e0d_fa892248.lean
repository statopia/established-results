import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_1235169016_83866448_0d72800f
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3149717691_e9e8c064_39fe4231

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1139438771_d1304e0d : ∀ (D : ℕ) (hD : 1 ≤ D) (Θ : FNN)
    (hH : Θ.H = D) (hpD1 : Θ.p (D + 1) = 1)
    (hadm : ∀ j : ℕ, j ≤ D - 1 →
      (∀ I ∈ Θ.Ical (j + 1),
        I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (j + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) ∨
        I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (j + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∧
      (Finset.univ.filter (fun k : Fin (Θ.p (j + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2)) ∈
        Θ.Ical (j + 1) ∧
      (Finset.univ.filter (fun k : Fin (Θ.p (j + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∈
        Θ.Ical (j + 1)),
    ssnpNorm Θ 0 =
      max
        (opNorm (subMat (Θ.W 0)
          (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
          Finset.univ))
        (opNorm (subMat (Θ.W 0)
          (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
          Finset.univ)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ D - 1 →
      ssnpNorm Θ i =
        max
          (max
            (opNorm (subMat (Θ.W i)
              (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
              (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
            (opNorm (subMat (Θ.W i)
              (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
              (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))
          (max
            (opNorm (subMat (Θ.W i)
              (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
              (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
            (opNorm (subMat (Θ.W i)
              (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
              (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))) ∧
    ssnpNorm Θ D =
      max
        (opNorm (subMat (Θ.W D)
          (Finset.univ.filter (fun k : Fin (Θ.p (D + 1)) => (k : ℕ) = 0))
          (Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
        (opNorm (subMat (Θ.W D)
          (Finset.univ.filter (fun k : Fin (Θ.p (D + 1)) => (k : ℕ) = 0))
          (Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))) := by
  /- @proof-region region.target-node.session.41424801077ae984 begin -/
  intro D hD Θ hH hpD1 hadm
  have four : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ) (𝓘 : Finset (Finset m)) (𝓙 : Finset (Finset n))
      (R1 R2 : Finset m) (C1 C2 : Finset n),
      (∀ I ∈ 𝓘, I ⊆ R1 ∨ I ⊆ R2) → R1 ∈ 𝓘 → R2 ∈ 𝓘 →
      (∀ J ∈ 𝓙, J ⊆ C1 ∨ J ⊆ C2) → C1 ∈ 𝓙 → C2 ∈ 𝓙 →
      sSup {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} =
        max (max (opNorm (subMat A R1 C1)) (opNorm (subMat A R1 C2)))
          (max (opNorm (subMat A R2 C1)) (opNorm (subMat A R2 C2))) := by
    intro m n _ _ _ A 𝓘 𝓙 R1 R2 C1 C2 hR hR1 hR2 hC hC1 hC2
    have hbound : ∀ c ∈ {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)},
        c ≤ max (max (opNorm (subMat A R1 C1)) (opNorm (subMat A R1 C2)))
          (max (opNorm (subMat A R2 C1)) (opNorm (subMat A R2 C2))) := by
      rintro c ⟨I, hI, J, hJ, rfl⟩
      rcases hR I hI with hI1 | hI2 <;> rcases hC J hJ with hJ1 | hJ2
      · exact le_trans (statopia_math_node_1235169016_83866448 A I R1 J C1 hI1 hJ1)
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (statopia_math_node_1235169016_83866448 A I R1 J C2 hI1 hJ2)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (statopia_math_node_1235169016_83866448 A I R2 J C1 hI2 hJ1)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (statopia_math_node_1235169016_83866448 A I R2 J C2 hI2 hJ2)
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have hbdd : BddAbove {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} := ⟨_, hbound⟩
    have hne : ({c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} : Set ℝ).Nonempty :=
      ⟨_, R1, hR1, C1, hC1, rfl⟩
    refine le_antisymm (csSup_le hne hbound) ?_
    have e1 : opNorm (subMat A R1 C1) ≤
        sSup {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} :=
      le_csSup hbdd ⟨R1, hR1, C1, hC1, rfl⟩
    have e2 : opNorm (subMat A R1 C2) ≤
        sSup {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} :=
      le_csSup hbdd ⟨R1, hR1, C2, hC2, rfl⟩
    have e3 : opNorm (subMat A R2 C1) ≤
        sSup {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} :=
      le_csSup hbdd ⟨R2, hR2, C1, hC1, rfl⟩
    have e4 : opNorm (subMat A R2 C2) ≤
        sSup {c : ℝ | ∃ I ∈ 𝓘, ∃ J ∈ 𝓙, c = opNorm (subMat A I J)} :=
      le_csSup hbdd ⟨R2, hR2, C2, hC2, rfl⟩
    exact max_le (max_le e1 e2) (max_le e3 e4)
  have hrow0 := hadm 0 (Nat.zero_le (D - 1))
  refine ⟨?_, ?_, ?_⟩
  · set F1 := Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) with hF1
    set F2 := Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) with hF2
    have hsub : ∀ I ∈ Θ.Ical 1, I ⊆ F1 ∨ I ⊆ F2 := hrow0.1
    have hmem1 : F1 ∈ Θ.Ical 1 := hrow0.2.1
    have hmem2 : F2 ∈ Θ.Ical 1 := hrow0.2.2
    rw [show ssnpNorm Θ 0 =
          max (max (opNorm (subMat (Θ.W 0) F1 Finset.univ)) (opNorm (subMat (Θ.W 0) F1 Finset.univ)))
            (max (opNorm (subMat (Θ.W 0) F2 Finset.univ)) (opNorm (subMat (Θ.W 0) F2 Finset.univ)))
        from four (Θ.W 0) (Θ.Ical 1) (Θ.Ical 0) F1 F2 Finset.univ Finset.univ hsub hmem1 hmem2
          (fun J _ => Or.inl (Finset.subset_univ J))
          (Finset.mem_singleton_self Finset.univ) (Finset.mem_singleton_self Finset.univ)]
    simp
  · intro i hi1 hiD
    set R1 := Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) with hR1
    set R2 := Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) with hR2
    set C1 := Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) with hC1
    set C2 := Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) with hC2
    have hrow := hadm i hiD
    have hcol := hadm (i - 1) (by omega)
    rw [show i - 1 + 1 = i from by omega] at hcol
    exact four (Θ.W i) (Θ.Ical (i + 1)) (Θ.Ical i) R1 R2 C1 C2 hrow.1 hrow.2.1 hrow.2.2
      hcol.1 hcol.2.1 hcol.2.2
  · set Rf := Finset.univ.filter (fun k : Fin (Θ.p (D + 1)) => (k : ℕ) = 0) with hRfdef
    set C1 := Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) with hC1
    set C2 := Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) with hC2
    have hcol := hadm (D - 1) (le_refl (D - 1))
    rw [show D - 1 + 1 = D from by omega] at hcol
    have hRfuniv : Rf = Finset.univ := by
      rw [hRfdef]
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have ha := a.isLt
      omega
    have hpos : 0 < Θ.p (D + 1) := by omega
    have huniv_eq : (Finset.univ : Finset (Fin (Θ.p (D + 1)))) = {⟨0, hpos⟩} := by
      ext a
      constructor
      · intro _
        simp only [Finset.mem_singleton]
        exact Fin.ext (by omega)
      · intro _
        exact Finset.mem_univ a
    have hmem_out : (Finset.univ : Finset (Fin (Θ.p (D + 1)))) ∈ outIdx (Θ.p (D + 1)) := by
      unfold outIdx
      rw [dif_pos hpos]
      simp only [Finset.mem_singleton]
      exact huniv_eq
    have hunivTop : (Finset.univ : Finset (Fin (Θ.p (D + 1)))) ∈ Θ.Ical (D + 1) := by
      have hIc : Θ.Ical (D + 1) = outIdx (Θ.p (D + 1)) := by
        show (if D < Θ.H then admissibleSets (Θ.W D) (Θ.b D) else outIdx (Θ.p (D + 1))) =
          outIdx (Θ.p (D + 1))
        rw [if_neg (by omega : ¬ D < Θ.H)]
      rw [hIc]
      exact hmem_out
    rw [hRfuniv]
    rw [show ssnpNorm Θ D =
          max (max (opNorm (subMat (Θ.W D) Finset.univ C1)) (opNorm (subMat (Θ.W D) Finset.univ C2)))
            (max (opNorm (subMat (Θ.W D) Finset.univ C1)) (opNorm (subMat (Θ.W D) Finset.univ C2)))
        from four (Θ.W D) (Θ.Ical (D + 1)) (Θ.Ical D) Finset.univ Finset.univ C1 C2
          (fun I _ => Or.inl (Finset.subset_univ I)) hunivTop hunivTop hcol.1 hcol.2.1 hcol.2.2]
    simp
  /- @proof-region region.target-node.session.41424801077ae984 end -/

end Statlib.Imported
end

