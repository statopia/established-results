import Statlib.Nonparametric.Vocabulary.Loss
import Statlib.StatFoundation.EmpiricalProcess.RademacherContraction
import Statlib.StatFoundation.Vocabulary.EmpiricalProcess
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_567435740_a4e462dc : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (T : Finset (Fin n → Fin m → ℝ))
    (hT : ∀ u ∈ T, ∀ (i : Fin n) (j : Fin m), |u i j| ≤ 2 * b),
    (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          finsetSupZero T (fun u =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|)
      ≤ 8 * b *
        ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            finsetSupZero T (fun u =>
              |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * u i j|)) := by
  /- @proof-region region.target-node.session.8121044c1b20a68e begin -/
  intro n m hn hm b hb T hT
  by_cases hT0 : T = ∅
  · subst hT0
    simp [finsetSupZero]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
    by_cases hb0 : b = 0
    · subst hb0
      have hzero : ∀ u ∈ T, ∀ (i : Fin n) (j : Fin m), u i j = 0 := by
        intro u hu i j
        have h := hT u hu i j
        have h' : |u i j| ≤ 0 := by simpa using h
        exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))
      have hle0 : ∀ σ : Fin n → Fin m → Bool,
          finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|) ≤ 0 := by
        intro σ
        rw [finsetSupZero, dif_pos hTne, Finset.sup'_le_iff]
        intro u hu
        have h1 : ∀ (i : Fin n) (j : Fin m), u i j = 0 := hzero u hu
        simp [h1]
      have hWnn : (0:ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ := by positivity
      calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)
          ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, (0:ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hWnn
            exact Finset.sum_le_sum (fun σ _ => hle0 σ)
        _ = 8 * 0 * ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)) := by simp
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hR : (0:ℝ) < 2 * b := by linarith
      have hDpos : (0:ℝ) < (n : ℝ) * (m : ℝ) := by
        have h1 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        have h2 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
        exact mul_pos h1 h2
      have hDinv : (0:ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := le_of_lt (inv_pos.mpr hDpos)
      let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
      let Λ : (Fin (n * m) → Bool) ≃ (Fin n → Fin m → Bool) :=
        { toFun := fun ε i j => ε (e (i, j))
          invFun := fun σ k => σ (e.symm k).1 (e.symm k).2
          left_inv := by intro ε; funext k; simp
          right_inv := by intro σ; funext i j; simp }
      have hcard : Fintype.card (Fin n → Fin m → Bool) = Fintype.card (Fin (n * m) → Bool) := (Fintype.card_congr Λ).symm
      have hscale : ∀ (c : ℝ), 0 ≤ c → ∀ (F : (Fin n → Fin m → ℝ) → ℝ),
          finsetSupZero T (fun u => c * F u) = c * finsetSupZero T F := by
        intro c hc F
        rw [finsetSupZero, dif_pos hTne, finsetSupZero, dif_pos hTne]
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          intro u hu
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' F hu) hc
        · rw [Finset.le_sup'_iff]
          obtain ⟨u, hu, hle⟩ := (Finset.le_sup'_iff hTne).mp (le_refl (T.sup' hTne F))
          exact ⟨u, hu, mul_le_mul_of_nonneg_left hle hc⟩
      have hsummand : ∀ (σ : Fin n → Fin m → Bool),
          finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)
            = ((n : ℝ) * (m : ℝ))⁻¹ * finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|) := by
        intro σ
        rw [show (fun u : Fin n → Fin m → ℝ => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)
              = (fun u => ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|) from by
            funext u
            rw [abs_mul, abs_of_nonneg hDinv]]
        exact hscale _ hDinv _
      have hsummand2 : ∀ (σ : Fin n → Fin m → Bool),
          finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)
            = ((n : ℝ) * (m : ℝ))⁻¹ * finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|) := by
        intro σ
        rw [show (fun u : Fin n → Fin m → ℝ => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)
              = (fun u => ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|) from by
            funext u
            rw [abs_mul, abs_of_nonneg hDinv]]
        exact hscale _ hDinv _
      have hbridge : ∀ (F : (Fin n → Fin m → Bool) → ℝ),
          (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * (∑ σ : Fin n → Fin m → Bool, F σ)
            = Finset.univ.expect (fun ε : Fin (n * m) → Bool => F (Λ ε)) := by
        intro F
        rw [Finset.expect_eq_sum_div_card, ← Equiv.sum_comp Λ F, hcard, Finset.card_univ]
        field_simp
      let SQ : (Fin n → Fin m → Bool) → (Fin n → Fin m → ℝ) → ℝ :=
        fun σ u => ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2
      let LN : (Fin n → Fin m → Bool) → (Fin n → Fin m → ℝ) → ℝ :=
        fun σ u => ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j
      have hmain : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |SQ (Λ ε) u|))
          ≤ 8 * b * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |LN (Λ ε) u|)) := by
        have hsgn : ∀ x : Bool, Statlib.StatFoundation.Vocabulary.rademacherSign x = repeatedMeasuresRademacherSign x := by
          intro x
          cases x <;> simp [Statlib.StatFoundation.Vocabulary.rademacherSign, repeatedMeasuresRademacherSign]
        have hsneg : ∀ x : Bool, repeatedMeasuresRademacherSign (!x) = -repeatedMeasuresRademacherSign x := by
          intro x
          cases x <;> simp [repeatedMeasuresRademacherSign]
        have hexp : ∀ (F : (Fin (n * m) → Bool) → ℝ),
            Finset.univ.expect F = (Fintype.card (Fin (n * m) → Bool) : ℝ)⁻¹ * ∑ ε : Fin (n * m) → Bool, F ε := by
          intro F
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
          field_simp
        let flipE : (Fin (n * m) → Bool) ≃ (Fin (n * m) → Bool) :=
          { toFun := fun ε k => !ε k
            invFun := fun ε k => !ε k
            left_inv := by intro ε; funext k; simp
            right_inv := by intro ε; funext k; simp }
        set fl : (Fin (n * m) → Bool) → (Fin (n * m) → Bool) := fun ε k => !ε k with hfl
        have hflipE : ∀ (F : (Fin (n * m) → Bool) → ℝ),
            Finset.univ.expect (fun ε => F (fl ε)) = Finset.univ.expect F := by
          intro F
          rw [hexp (fun ε => F (fl ε)), hexp F]
          congr 1
          exact Equiv.sum_comp flipE F
        have hadd : ∀ (f g : (Fin (n * m) → Bool) → ℝ),
            Finset.univ.expect (fun ε => f ε + g ε) = Finset.univ.expect f + Finset.univ.expect g := by
          intro f g
          rw [hexp (fun ε => f ε + g ε), hexp f, hexp g, Finset.sum_add_distrib]
          ring
        set z : Fin n → Fin m → ℝ := fun _ _ => 0 with hz
        set T' : Finset (Fin n → Fin m → ℝ) := insert z T with hT'def
        have hzmem : z ∈ T' := by rw [hT'def]; exact Finset.mem_insert_self _ _
        have hT'ne : T'.Nonempty := ⟨z, hzmem⟩
        have hTsub : ∀ u ∈ T, u ∈ T' := by
          intro u hu
          rw [hT'def]
          exact Finset.mem_insert_of_mem hu
        set idx : Fin T'.card → {u // u ∈ T'} := fun j => (Finset.equivFin T').symm j with hidxdef
        set a : Fin T'.card → Fin (n * m) → ℝ := fun j k => (idx j).1 (e.symm k).1 (e.symm k).2 with hadef
        have hab : ∀ (j : Fin T'.card) (k : Fin (n * m)), |a j k| ≤ 2 * b := by
          intro j k
          have hmem : (idx j).1 ∈ insert z T := by rw [← hT'def]; exact (idx j).2
          rcases Finset.mem_insert.mp hmem with h | h
          · have hzero : a j k = 0 := by simp [hadef, h, hz]
            rw [hzero, abs_zero]
            linarith
          · exact hT _ h _ _
        have hreS : ∀ (ε : Fin (n * m) → Bool) (u : Fin n → Fin m → ℝ),
            (∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * u (e.symm k).1 (e.symm k).2 ^ 2) = SQ (Λ ε) u := by
          intro ε u
          have key : ∀ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * u (e.symm k).1 (e.symm k).2 ^ 2
              = repeatedMeasuresRademacherSign (ε (e (e.symm k))) * u (e.symm k).1 (e.symm k).2 ^ 2 := by
            intro k
            rw [Equiv.apply_symm_apply]
          rw [Finset.sum_congr rfl (fun k _ => key k),
            Equiv.sum_comp e.symm (fun p : Fin n × Fin m => repeatedMeasuresRademacherSign (ε (e p)) * u p.1 p.2 ^ 2),
            ← Finset.univ_product_univ, Finset.sum_product]
          rfl
        have hreL : ∀ (ε : Fin (n * m) → Bool) (u : Fin n → Fin m → ℝ),
            (∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * u (e.symm k).1 (e.symm k).2) = LN (Λ ε) u := by
          intro ε u
          have key : ∀ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * u (e.symm k).1 (e.symm k).2
              = repeatedMeasuresRademacherSign (ε (e (e.symm k))) * u (e.symm k).1 (e.symm k).2 := by
            intro k
            rw [Equiv.apply_symm_apply]
          rw [Finset.sum_congr rfl (fun k _ => key k),
            Equiv.sum_comp e.symm (fun p : Fin n × Fin m => repeatedMeasuresRademacherSign (ε (e p)) * u p.1 p.2),
            ← Finset.univ_product_univ, Finset.sum_product]
          rfl
        have hsup_enum : ∀ (S : Finset (Fin n → Fin m → ℝ)) (hS : S.Nonempty) (f : (Fin n → Fin m → ℝ) → ℝ),
            S.sup' hS f = Finset.univ.sup' ⟨⟨0, Finset.card_pos.mpr hS⟩, Finset.mem_univ _⟩ (fun j => f ((Finset.equivFin S).symm j).1) := by
          intro S hS f
          refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]
            intro u hu
            have h := Finset.le_sup' (fun j => f ((Finset.equivFin S).symm j).1) (Finset.mem_univ (Finset.equivFin S ⟨u, hu⟩))
            rwa [Equiv.symm_apply_apply] at h
          · rw [Finset.sup'_le_iff]
            intro j _
            exact Finset.le_sup' f ((Finset.equivFin S).symm j).2
        have hSQenum : ∀ (ε : Fin (n * m) → Bool),
            Finset.univ.sup' ⟨⟨0, Finset.card_pos.mpr hT'ne⟩, Finset.mem_univ _⟩ (fun j : Fin T'.card => ∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * a j k ^ 2)
              = T'.sup' hT'ne (fun u => SQ (Λ ε) u) := by
          intro ε
          rw [hsup_enum T' hT'ne (fun u => SQ (Λ ε) u)]
          congr 1
          funext j
          exact hreS ε (idx j).1
        have hLNum : ∀ (ε : Fin (n * m) → Bool),
            Finset.univ.sup' ⟨⟨0, Finset.card_pos.mpr hT'ne⟩, Finset.mem_univ _⟩ (fun j : Fin T'.card => ∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * a j k)
              = T'.sup' hT'ne (fun u => LN (Λ ε) u) := by
          intro ε
          rw [hsup_enum T' hT'ne (fun u => LN (Λ ε) u)]
          congr 1
          funext j
          exact hreL ε (idx j).1
        have hcontr := Statlib.StatFoundation.EmpiricalProcess.localized_square_rademacher_contraction_one_sided (n * m) T'.card (Nat.mul_pos (by omega) (by omega)) (Finset.card_pos.mpr hT'ne) (2 * b) hR a hab
        simp only [hsgn] at hcontr
        have hEq1 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u))
            = Finset.univ.expect (fun ε : Fin (n * m) → Bool => Finset.univ.sup' ⟨⟨0, Finset.card_pos.mpr hT'ne⟩, Finset.mem_univ _⟩ (fun j : Fin T'.card => ∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * a j k ^ 2)) := by
          congr 1
          funext ε
          exact (hSQenum ε).symm
        have hEq2 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => LN (Λ ε) u))
            = Finset.univ.expect (fun ε : Fin (n * m) → Bool => Finset.univ.sup' ⟨⟨0, Finset.card_pos.mpr hT'ne⟩, Finset.mem_univ _⟩ (fun j : Fin T'.card => ∑ k : Fin (n * m), repeatedMeasuresRademacherSign (ε k) * a j k)) := by
          congr 1
          funext ε
          exact (hLNum ε).symm
        have hcontr2 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u))
            ≤ 2 * (2 * b) * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => LN (Λ ε) u)) := by
          rw [hEq1, hEq2]
          exact hcontr
        have hflipSQ : ∀ (ε : Fin (n * m) → Bool) (u : Fin n → Fin m → ℝ), SQ (Λ (fl ε)) u = - SQ (Λ ε) u := by
          intro ε u
          show (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (!(ε (e (i, j)))) * u i j ^ 2)
              = -(∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j ^ 2)
          simp only [hsneg, neg_mul]
          simp
        have hpt : ∀ (ε : Fin (n * m) → Bool),
            T.sup' hTne (fun u => |SQ (Λ ε) u|)
              ≤ T'.sup' hT'ne (fun u => SQ (Λ ε) u) + T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u) := by
          intro ε
          rw [Finset.sup'_le_iff]
          intro u hu
          have hzS : SQ (Λ ε) z = 0 := by
            show (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign ((Λ ε) i j) * z i j ^ 2) = 0
            simp [hz]
          have hA : (0:ℝ) ≤ T'.sup' hT'ne (fun u => SQ (Λ ε) u) := by
            have h := Finset.le_sup' (fun u => SQ (Λ ε) u) hzmem
            rwa [hzS] at h
          have hB : (0:ℝ) ≤ T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u) := by
            have hzS' : SQ (Λ (fl ε)) z = 0 := by
              show (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign ((Λ (fl ε)) i j) * z i j ^ 2) = 0
              simp [hz]
            have h := Finset.le_sup' (fun u => SQ (Λ (fl ε)) u) hzmem
            rwa [hzS'] at h
          have h1 : SQ (Λ ε) u ≤ T'.sup' hT'ne (fun u => SQ (Λ ε) u) :=
            Finset.le_sup' (fun u => SQ (Λ ε) u) (hTsub u hu)
          have h2 : -SQ (Λ ε) u ≤ T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u) := by
            have h := Finset.le_sup' (fun u => SQ (Λ (fl ε)) u) (hTsub u hu)
            rwa [hflipSQ ε u] at h
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hstep1 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |SQ (Λ ε) u|))
            ≤ Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u)
                + T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u)) :=
          Finset.expect_le_expect (fun ε _ => hpt ε)
        have hstep2 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u)
              + T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u))
            = 2 * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u)) := by
          rw [hadd]
          have hf : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ (fl ε)) u))
              = Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u)) :=
            hflipE (fun ε => T'.sup' hT'ne (fun u => SQ (Λ ε) u))
          rw [hf]
          ring
        have hR2 : Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => LN (Λ ε) u))
            ≤ Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |LN (Λ ε) u|)) := by
          apply Finset.expect_le_expect
          intro ε _
          rw [Finset.sup'_le_iff]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huT
          · have hzL : LN (Λ ε) z = 0 := by
              show (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign ((Λ ε) i j) * z i j) = 0
              simp [hz]
            rw [hzL]
            have hne2 := hTne
            obtain ⟨u₀, hu₀⟩ := hne2
            exact le_trans (abs_nonneg _) (Finset.le_sup' (fun u => |LN (Λ ε) u|) hu₀)
          · exact le_trans (le_abs_self _) (Finset.le_sup' (fun u => |LN (Λ ε) u|) huT)
        calc Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |SQ (Λ ε) u|))
            ≤ 2 * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => SQ (Λ ε) u)) :=
              hstep1.trans (le_of_eq hstep2)
          _ ≤ 2 * (2 * (2 * b) * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => LN (Λ ε) u))) := by
              apply mul_le_mul_of_nonneg_left hcontr2 (by norm_num)
          _ = 8 * b * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T'.sup' hT'ne (fun u => LN (Λ ε) u)) := by
              ring
          _ ≤ 8 * b * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |LN (Λ ε) u|)) := by
              apply mul_le_mul_of_nonneg_left hR2
              linarith
      have hLS : (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
            finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)
          = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j ^ 2|)) := by
        have hF : (fun σ : Fin n → Fin m → Bool => finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|))
            = (fun σ => finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)) := rfl
        calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
              finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)
            = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
                (((n : ℝ) * (m : ℝ))⁻¹ * finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)) := by
              congr 1
              exact Finset.sum_congr rfl (fun σ _ => hsummand σ)
          _ = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * (((n : ℝ) * (m : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)) := by
              congr 1
              rw [Finset.mul_sum]
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j ^ 2|)) := by ring
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign ((Λ ε) i j) * u i j ^ 2|)) := by
              rw [hbridge]
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j ^ 2|)) := by
              congr 1
              congr 1
              funext ε
              rw [finsetSupZero, dif_pos hTne]
              rfl
      have hRS : (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
            finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)
          = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j|)) := by
        calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
              finsetSupZero T (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)
            = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
                (((n : ℝ) * (m : ℝ))⁻¹ * finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)) := by
              congr 1
              exact Finset.sum_congr rfl (fun σ _ => hsummand2 σ)
          _ = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * (((n : ℝ) * (m : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)) := by
              congr 1
              rw [Finset.mul_sum]
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * u i j|)) := by ring
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => finsetSupZero T (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign ((Λ ε) i j) * u i j|)) := by
              rw [hbridge]
          _ = ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j|)) := by
              congr 1
              congr 1
              funext ε
              rw [finsetSupZero, dif_pos hTne]
              rfl
      rw [hLS, hRS]
      calc ((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j ^ 2|))
          ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (8 * b * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j|))) :=
            mul_le_mul_of_nonneg_left hmain hDinv
        _ = 8 * b * (((n : ℝ) * (m : ℝ))⁻¹ * Finset.univ.expect (fun ε : Fin (n * m) → Bool => T.sup' hTne (fun u => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (ε (e (i, j))) * u i j|))) := by ring
  /- @proof-region region.target-node.session.8121044c1b20a68e end -/

end
end Statlib.Imported

