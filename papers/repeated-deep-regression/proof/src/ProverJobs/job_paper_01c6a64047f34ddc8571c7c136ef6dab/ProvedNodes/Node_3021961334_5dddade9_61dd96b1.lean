import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_567435740_a4e462dc_c7f2f1aa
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
theorem statopia_math_node_3021961334_5dddade9 : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (b1 : ℝ) (hb1 : 0 < b1)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ))
    (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1),
    ∫ ω, (((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool,
          ⨆ f ∈ S,
            |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) *
                  (f (X ω i j) - f0 (X ω i j)) ^ 2|) ∂μ
      ≤ 8 * b1 * (∫ ω, (((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool,
          ⨆ f ∈ S,
            |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) *
                  (f (X ω i j) - f0 (X ω i j))|) ∂μ) := by
  /- @proof-region region.target-node.session.38fcee7217549255 begin -/
  intro Ωs instΩs Ωp instΩp μ instμ n m hn hm X hX_meas b1 hb1 f0 hf0_meas hf0_bound S hS_meas hS_bound
  set L : Ωp → ℝ := fun ω =>
      ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
          |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2| with hL
  set Lr : Ωp → ℝ := fun ω =>
      ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
          |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| with hLr
  have hfszA : ∀ (I : Finset (Fin n → Fin m → ℝ)) (F : (Fin n → Fin m → ℝ) → ℝ),
      (∀ i ∈ I, 0 ≤ F i) → finsetSupZero I F = ⨆ i ∈ I, F i := by
    intro I F hF
    have h0 : 0 ≤ ⨆ i ∈ I, F i :=
      Real.iSup_nonneg fun i => Real.iSup_nonneg fun hi => hF i hi
    rw [finsetSupZero]
    split_ifs with hI
    · have h0' : 0 ≤ I.sup' hI F := by
        obtain ⟨b, hb⟩ := hI
        exact le_trans (hF b hb) (Finset.le_sup' F hb)
      have hbdd : BddAbove (Set.range (fun i => ⨆ (_ : i ∈ I), F i)) :=
        ⟨max 0 (I.sup' hI F), by
          rintro y ⟨i, rfl⟩
          exact Real.iSup_le
            (fun hi => le_trans (Finset.le_sup' F hi) (le_max_right _ _))
            (le_trans h0' (le_max_right _ _))⟩
      refine le_antisymm ?_ ?_
      · refine (Finset.sup'_le_iff hI F).mpr ?_
        intro b hb
        have h1 : F b ≤ ⨆ (_ : b ∈ I), F b :=
          le_ciSup ⟨F b, by rintro y ⟨h, rfl⟩; exact le_rfl⟩ hb
        exact le_trans h1 (le_ciSup hbdd b)
      · exact Real.iSup_le (fun i => Real.iSup_le (fun hi => Finset.le_sup' F hi) h0') h0'
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      rw [hI0]
      have hz : (⨆ i ∈ (∅ : Finset (Fin n → Fin m → ℝ)), F i) = 0 := by
        refine le_antisymm ?_ ?_
        · exact Real.iSup_le (fun i =>
            Real.iSup_le (fun hi => absurd hi (by simp)) le_rfl) le_rfl
        · exact Real.iSup_nonneg fun i =>
            Real.iSup_nonneg fun hi => absurd hi (by simp)
      rw [hz]
  have hfszB : ∀ (I : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ℝ),
      (∀ i ∈ I, 0 ≤ F i) → finsetSupZero I F = ⨆ i ∈ I, F i := by
    intro I F hF
    have h0 : 0 ≤ ⨆ i ∈ I, F i :=
      Real.iSup_nonneg fun i => Real.iSup_nonneg fun hi => hF i hi
    rw [finsetSupZero]
    split_ifs with hI
    · have h0' : 0 ≤ I.sup' hI F := by
        obtain ⟨b, hb⟩ := hI
        exact le_trans (hF b hb) (Finset.le_sup' F hb)
      have hbdd : BddAbove (Set.range (fun i => ⨆ (_ : i ∈ I), F i)) :=
        ⟨max 0 (I.sup' hI F), by
          rintro y ⟨i, rfl⟩
          exact Real.iSup_le
            (fun hi => le_trans (Finset.le_sup' F hi) (le_max_right _ _))
            (le_trans h0' (le_max_right _ _))⟩
      refine le_antisymm ?_ ?_
      · refine (Finset.sup'_le_iff hI F).mpr ?_
        intro b hb
        have h1 : F b ≤ ⨆ (_ : b ∈ I), F b :=
          le_ciSup ⟨F b, by rintro y ⟨h, rfl⟩; exact le_rfl⟩ hb
        exact le_trans h1 (le_ciSup hbdd b)
      · exact Real.iSup_le (fun i => Real.iSup_le (fun hi => Finset.le_sup' F hi) h0') h0'
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      rw [hI0]
      have hz : (⨆ i ∈ (∅ : Finset (Ωs → ℝ)), F i) = 0 := by
        refine le_antisymm ?_ ?_
        · exact Real.iSup_le (fun i =>
            Real.iSup_le (fun hi => absurd hi (by simp)) le_rfl) le_rfl
        · exact Real.iSup_nonneg fun i =>
            Real.iSup_nonneg fun hi => absurd hi (by simp)
      rw [hz]
  have hpt : ∀ ω, L ω ≤ 8 * b1 * Lr ω := by
    intro ω
    set g : (Ωs → ℝ) → (Fin n → Fin m → ℝ) := fun f i j => f (X ω i j) - f0 (X ω i j) with hg
    have hT : ∀ u ∈ S.image g, ∀ (i : Fin n) (j : Fin m), |u i j| ≤ 2 * b1 := by
      intro u hu i j
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
      have h1 : |g f i j| = |f (X ω i j) - f0 (X ω i j)| := by rw [hg]
      rw [h1]
      calc |f (X ω i j) - f0 (X ω i j)| ≤ |f (X ω i j)| + |f0 (X ω i j)| := by
            simpa using abs_add_le (f (X ω i j)) (-(f0 (X ω i j)))
        _ ≤ b1 + b1 := by linarith [hS_bound f hf (X ω i j), hf0_bound (X ω i j)]
        _ = 2 * b1 := by ring
    have hbr : ∀ (F : (Fin n → Fin m → ℝ) → ℝ), (∀ u ∈ S.image g, 0 ≤ F u) →
        finsetSupZero (S.image g) F = ⨆ f ∈ S, F (g f) := by
      intro F hF
      have hF' : ∀ f ∈ S, 0 ≤ F (g f) :=
        fun f hf => hF (g f) (Finset.mem_image_of_mem g hf)
      have h0 : 0 ≤ ⨆ f ∈ S, F (g f) :=
        Real.iSup_nonneg fun f => Real.iSup_nonneg fun hf => hF' f hf
      have h0img : 0 ≤ ⨆ u ∈ S.image g, F u :=
        Real.iSup_nonneg fun u => Real.iSup_nonneg fun hu => hF u hu
      have hstep : finsetSupZero (S.image g) F = ⨆ u ∈ S.image g, F u :=
        hfszA (S.image g) F hF
      rw [hstep]
      refine le_antisymm ?_ ?_
      · refine Real.iSup_le (fun u => Real.iSup_le (fun hu => ?_) h0) h0
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
        have hSne : S.Nonempty := ⟨f, hf⟩
        have h1 : F (g f) ≤ ⨆ (_ : f ∈ S), F (g f) :=
          le_ciSup ⟨F (g f), by rintro y ⟨h, rfl⟩; exact le_rfl⟩ hf
        have hbdd : BddAbove (Set.range (fun f' => ⨆ (_ : f' ∈ S), F (g f'))) :=
          ⟨max 0 (S.sup' hSne fun f' => F (g f')), by
            rintro y ⟨f', rfl⟩
            exact Real.iSup_le
              (fun h => le_trans (Finset.le_sup' (fun f' => F (g f')) h) (le_max_right _ _))
              (le_max_left _ _)⟩
        exact le_trans h1 (le_ciSup hbdd f)
      · refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) h0img) h0img
        have hmem : g f ∈ S.image g := Finset.mem_image_of_mem g hf
        have h1 : F (g f) ≤ ⨆ (_ : g f ∈ S.image g), F (g f) :=
          le_ciSup ⟨F (g f), by rintro y ⟨h, rfl⟩; exact le_rfl⟩ hmem
        have hbdd : BddAbove (Set.range (fun u => ⨆ (_ : u ∈ S.image g), F u)) :=
          ⟨max 0 ((S.image g).sup' ⟨g f, hmem⟩ F), by
            rintro y ⟨u, rfl⟩
            exact Real.iSup_le
              (fun h => le_trans (Finset.le_sup' F h) (le_max_right _ _))
              (le_max_left _ _)⟩
        exact le_trans h1 (le_ciSup hbdd (g f))
    have hsq : ∀ σ : Fin n → Fin m → Bool,
        (⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|)
          = finsetSupZero (S.image g) (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|) := by
      intro σ
      rw [hbr (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|) (by intro u hu; positivity)]
    have hlin : ∀ σ : Fin n → Fin m → Bool,
        (⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
          = finsetSupZero (S.image g) (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * u i j|) := by
      intro σ
      rw [hbr (fun u => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * u i j|) (by intro u hu; positivity)]
    have hchild := statopia_math_node_567435740_a4e462dc n m hn hm b1 hb1.le (S.image g) hT
    have hsum_sq :
        (∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|)
          = ∑ σ : Fin n → Fin m → Bool, finsetSupZero (S.image g) (fun u =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|) :=
      Finset.sum_congr rfl fun σ _ => hsq σ
    have hsum_lin :
        (∑ σ : Fin n → Fin m → Bool, finsetSupZero (S.image g) (fun u =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * u i j|))
          = ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| :=
      Finset.sum_congr rfl fun σ _ => (hlin σ).symm
    have hgoal : L ω = ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool, finsetSupZero (S.image g) (fun u =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|) := by
      simp only [hL]
      rw [hsum_sq]
    calc L ω = ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
        ∑ σ : Fin n → Fin m → Bool, finsetSupZero (S.image g) (fun u =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (u i j) ^ 2|) := hgoal
      _ ≤ 8 * b1 * (((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
          ∑ σ : Fin n → Fin m → Bool, finsetSupZero (S.image g) (fun u =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * u i j|)) := hchild
      _ = 8 * b1 * Lr ω := by
          simp only [hLr]
          rw [hsum_lin]
  have hLnn : ∀ ω, 0 ≤ L ω := by
    intro ω
    simp only [hL]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => ?_)
    exact Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => abs_nonneg _
  have hbdd : ∀ ω, |Lr ω| ≤ 2 * b1 := by
    intro ω
    have hn0 : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hm0 : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hN : (0:ℝ) < (n:ℝ) * (m:ℝ) := mul_pos hn0 hm0
    have hcell : ∀ f ∈ S, ∀ (i : Fin n) (j : Fin m),
        |f (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := by
      intro f hf i j
      calc |f (X ω i j) - f0 (X ω i j)| ≤ |f (X ω i j)| + |f0 (X ω i j)| := by
            simpa using abs_add_le (f (X ω i j)) (-(f0 (X ω i j)))
        _ ≤ b1 + b1 := by linarith [hS_bound f hf (X ω i j), hf0_bound (X ω i j)]
        _ = 2 * b1 := by ring
    have hterm : ∀ (σ : Fin n → Fin m → Bool) (f : Ωs → ℝ), f ∈ S →
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
      intro σ f hf
      have hbound : |∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
            ≤ (n:ℝ) * (m:ℝ) * (2 * b1) := by
        calc |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
            ≤ ∑ i : Fin n, |∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| :=
              Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i : Fin n => ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)))
          _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                |repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| := by
              refine Finset.sum_le_sum fun i _ =>
                Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun j : Fin m =>
                  repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)))
          _ = ∑ i : Fin n, ∑ j : Fin m, |f (X ω i j) - f0 (X ω i j)| := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, repeatedMeasuresRademacherSign]
              split_ifs <;> simp
          _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1) := by
              exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell f hf i j
          _ = (n:ℝ) * (m:ℝ) * (2 * b1) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
        _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n:ℝ) * (m:ℝ) * (2 * b1)) :=
            mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.mpr hN))
        _ = 2 * b1 := by
            field_simp
    have hsup : ∀ σ : Fin n → Fin m → Bool,
        (⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|) ≤ 2 * b1 := by
      intro σ
      have h2b : (0:ℝ) ≤ 2 * b1 := by linarith
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => hterm σ f hf) h2b) h2b
    have hnn : 0 ≤ Lr ω := by
      simp only [hLr]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ =>
        Real.iSup_nonneg fun f => Real.iSup_nonneg fun hf => abs_nonneg _)
    have hle : Lr ω ≤ 2 * b1 := by
      simp only [hLr]
      have h1 : (∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
          ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
        calc (∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
            ≤ ∑ _σ : Fin n → Fin m → Bool, (2 * b1) := Finset.sum_le_sum fun σ _ => hsup σ
          _ = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcnt : (0:ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
        have hpos : 0 < Fintype.card (Fin n → Fin m → Bool) := Fintype.card_pos
        exact_mod_cast hpos
      calc ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
            ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S,
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
              ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hcnt))
        _ = 2 * b1 := by
            field_simp
    exact abs_le.mpr ⟨by linarith, hle⟩
  have hInt : Integrable (fun ω => 8 * b1 * Lr ω) μ := by
    have hmeas : Measurable Lr := by
      simp only [hLr]
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum (s := Finset.univ) ?_
      intro σ _
      set G : Ωp → (Ωs → ℝ) → ℝ := fun ω f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| with hG
      change Measurable (fun ω => ⨆ f ∈ S, G ω f)
      have hGmeas : ∀ f ∈ S, Measurable (fun ω => G ω f) := by
        intro f hf
        rw [hG]
        refine Measurable.abs ?_
        refine Measurable.const_mul ?_ _
        refine Finset.measurable_sum (s := Finset.univ) ?_
        intro i _
        refine Finset.measurable_sum (s := Finset.univ) ?_
        intro j _
        refine Measurable.mul measurable_const ?_
        exact ((hS_meas f hf).comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
      have hEq : (fun ω => ⨆ f ∈ S, G ω f) = fun ω => finsetSupZero S (fun f => G ω f) := by
        funext ω
        exact (hfszB S (fun f => G ω f) (fun f hf => by rw [hG]; positivity)).symm
      rw [hEq]
      by_cases hS : S.Nonempty
      · have hfun : (fun ω => finsetSupZero S (fun f => G ω f)) =
            S.sup' hS (fun f ω => G ω f) := by
          funext ω
          simp only [finsetSupZero, dif_pos hS]
          rw [Finset.sup'_apply]
        rw [hfun]
        exact Finset.measurable_sup' hS (fun f hf => hGmeas f hf)
      · have hfun : (fun ω => finsetSupZero S (fun f => G ω f)) = fun _ => (0:ℝ) := by
          funext ω
          simp only [finsetSupZero, dif_neg hS]
        rw [hfun]
        exact measurable_const
    have hIntLr : Integrable Lr μ := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * b1)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hbdd ω
    exact hIntLr.const_mul (8 * b1)
  have hmain : ∫ ω, L ω ∂μ ≤ 8 * b1 * ∫ ω, Lr ω ∂μ := by
    calc ∫ ω, L ω ∂μ ≤ ∫ ω, 8 * b1 * Lr ω ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall hLnn) hInt
            (Filter.Eventually.of_forall hpt)
      _ = 8 * b1 * ∫ ω, Lr ω ∂μ := by rw [integral_const_mul]
  exact hmain
  /- @proof-region region.target-node.session.38fcee7217549255 end -/

end
end Statlib.Imported

