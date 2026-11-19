import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_32b330ab82eb4a2188b8b13c7f825739 (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h) :
    ∃ Θ : Net,
      Θ ∈ ssnnClass 2 5 (Real.sqrt (1 + c ^ 2)) ∧ Θ.p 0 = 2 ∧ Θ.p (Θ.D + 1) = 2 ∧
        (∀ H z : ℝ, 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
          Θ.eval (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z) =
            fun i : Fin (Θ.p (Θ.D + 1)) =>
              if (i : ℕ) = 0 then H + relu (c * tau t h z - H) else z) ∧
        (∀ H z : ℝ, 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin (Θ.p (Θ.D + 1)), (i : ℕ) = 0 →
            Θ.eval (fun j : Fin (Θ.p 0) => if (j : ℕ) = 0 then H else z) i =
              max H (c * tau t h z))
:= by
  /- @proof-region region.root.4168f7860b3c begin -/
  classical
  let pfun : ℕ → ℕ := fun ℓ => match ℓ with | 0 => 2 | 1 => 4 | 2 => 3 | _ => 0
  let Θ₁ : Net :=
    { D := 1,
      p := pfun,
      W := fun ℓ =>
        match ℓ with
        | 0 => fun (i : Fin 4) (j : Fin 2) =>
            if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
            else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
            else (if (j : ℕ) = 0 then (0 : ℝ) else -c)
        | 1 => fun (i : Fin 3) (j : Fin 4) =>
            if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            else if (i : ℕ) = 1 then
              (if (j : ℕ) = 2 then (-1 : ℝ) else if (j : ℕ) = 3 then (-1 : ℝ) else 0)
            else (if (j : ℕ) = 1 then (1 : ℝ) else 0)
        | _ => 0,
      b := fun ℓ =>
        match ℓ with
        | 0 => fun (i : Fin 4) =>
            if (i : ℕ) = 0 then (0 : ℝ) else if (i : ℕ) = 1 then (0 : ℝ)
            else if (i : ℕ) = 2 then -(c * t) else c * t
        | 1 => fun (i : Fin 3) =>
            if (i : ℕ) = 0 then (0 : ℝ) else if (i : ℕ) = 1 then c * h / 2 else 0
        | _ => 0 }
  have hD₁ : Θ₁.D = 1 := rfl
  have hp0 : Θ₁.p 0 = 2 := rfl
  have hp1 : Θ₁.p 1 = 4 := rfl
  have hp2 : Θ₁.p 2 = 3 := rfl
  have hw : Θ₁.width = 4 := by
    have hwr : Θ₁.width = (Finset.range 3).sup Θ₁.p := rfl
    rw [hwr]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le ?_
      intro ℓ hℓ
      simp only [Finset.mem_range] at hℓ
      interval_cases ℓ
      · exact show (2 : ℕ) ≤ 4 by decide
      · exact show (4 : ℕ) ≤ 4 by decide
      · exact show (3 : ℕ) ≤ 4 by decide
    · have hmem : 1 ∈ Finset.range 3 := by decide
      have hle := Finset.le_sup (f := Θ₁.p) (s := Finset.range 3) hmem
      simpa [hp1] using hle
  have hW0 : ∀ (i : Fin (Θ₁.p 1)) (j : Fin (Θ₁.p 0)),
      Θ₁.W 0 i j =
        if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
        else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
        else (if (j : ℕ) = 0 then (0 : ℝ) else -c) := fun i j => rfl
  have hb0 : ∀ i : Fin (Θ₁.p 1),
      Θ₁.b 0 i =
        if (i : ℕ) = 0 then (0 : ℝ)
        else if (i : ℕ) = 1 then (0 : ℝ)
        else if (i : ℕ) = 2 then -(c * t)
        else c * t := fun i => rfl
  have hW1 : ∀ (i : Fin (Θ₁.p 2)) (j : Fin (Θ₁.p 1)),
      Θ₁.W 1 i j =
        if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (if (j : ℕ) = 2 then (-1 : ℝ) else if (j : ℕ) = 3 then (-1 : ℝ) else 0)
        else (if (j : ℕ) = 1 then (1 : ℝ) else 0) := fun i j => rfl
  have hb1 : ∀ i : Fin (Θ₁.p 2),
      Θ₁.b 1 i =
        if (i : ℕ) = 0 then (0 : ℝ)
        else if (i : ℕ) = 1 then c * h / 2
        else 0 := fun i => rfl
  have hval :=
    statopia_math_node_2554013209_45a2fcdb c t h hc hh Θ₁ hD₁ hp0 hp1 hp2 hW0 hb0 hW1 hb1
  have hf0 := statopia_math_node_4119645760_0e966e2b c t hc Θ₁ hD₁ hp0 hp1 hW0 hb0
  have hf1 := statopia_math_node_1689210389_7257604f c t h hc Θ₁ hD₁ hp0 hp1 hp2 hW0 hb0 hW1
  have hf0nn : 0 ≤ ssnpFactor Θ₁ 0 := by
    unfold ssnpFactor
    refine Real.sSup_nonneg ?_
    rintro r ⟨I, _, J, _, rfl⟩
    exact norm_nonneg _
  have hf1nn : 0 ≤ ssnpFactor Θ₁ 1 := by
    unfold ssnpFactor
    refine Real.sSup_nonneg ?_
    rintro r ⟨I, _, J, _, rfl⟩
    exact norm_nonneg _
  have hprod : rho Θ₁ = ssnpFactor Θ₁ 0 * ssnpFactor Θ₁ 1 := by
    unfold rho
    rw [show Θ₁.D + 1 = 2 from by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hrho1 : rho Θ₁ ≤ Real.sqrt (1 + c ^ 2) := by
    rw [hprod]
    have hS : (0 : ℝ) ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_nonneg _
    have h1 : ssnpFactor Θ₁ 0 * ssnpFactor Θ₁ 1 ≤ Real.sqrt (1 + c ^ 2) * 1 :=
      mul_le_mul hf0 hf1 hf1nn hS
    simpa using h1
  obtain ⟨Φ, hΦmem, hΦp0, hΦpD, hΦeval⟩ := statopia_math_node_2021975594_d03ebeaf
  have hΦmem' : Φ ∈ fnnClass 1 5 ∧ rho Φ ≤ 1 := hΦmem
  obtain ⟨hΦfnn, hΦrho⟩ := hΦmem'
  have hΦfnn' : Φ.D = 1 ∧ Φ.width ≤ 5 := hΦfnn
  obtain ⟨hΦD, hΦw⟩ := hΦfnn'
  have hcompat : Θ₁.p (Θ₁.D + 1) = Φ.p 0 := by
    rw [hΦp0]
    rfl
  obtain ⟨Θ, hΘD, hΘp0, hΘpD, hΘw, hΘrho, hΘeval⟩ :=
    statopia_math_node_3958161267_37435342 Θ₁ Φ hcompat
  have hΘD2 : Θ.D = 2 := by
    rw [hΘD, hD₁, hΦD]
  have hΘw5 : Θ.width ≤ 5 := by
    refine hΘw.trans ?_
    rw [hw]
    exact max_le (by norm_num) hΦw
  have hΘrho' : rho Θ ≤ Real.sqrt (1 + c ^ 2) := by
    calc rho Θ ≤ rho Φ * rho Θ₁ := hΘrho
      _ ≤ 1 * Real.sqrt (1 + c ^ 2) :=
          mul_le_mul hΦrho hrho1 (by rw [hprod]; exact mul_nonneg hf0nn hf1nn)
            (by norm_num)
      _ = Real.sqrt (1 + c ^ 2) := one_mul _
  have hΘp0' : Θ.p 0 = 2 := by rw [hΘp0, hp0]
  have hΘpD' : Θ.p (Θ.D + 1) = 2 := hΘpD.trans hΦpD
  have hcastval : ∀ {n m : ℕ} (he : n = m) (k : Fin n),
      ((Fin.cast he k : Fin m) : ℕ) = (k : ℕ) := by
    intro n m he k
    cases he
    rfl
  have hcastcast : ∀ {n m : ℕ} (he : n = m) (k : Fin n),
      Fin.cast he.symm (Fin.cast he k) = k := by
    intro n m he k
    apply Fin.ext
    rw [hcastval, hcastval]
  have hpoint : ∀ (H z : ℝ), 0 ≤ H → 0 ≤ z → ∀ i : Fin (Θ.p (Θ.D + 1)),
      Θ.eval (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z) i =
        if (i : ℕ) = 0 then max H (c * tau t h z) else z := by
    intro H z hH hz0 i
    have hmain :
        (fun j : Fin (Φ.p (Φ.D + 1)) =>
            Θ.eval (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z)
              (Fin.cast hΘpD.symm j)) =
          fun j : Fin (Φ.p (Φ.D + 1)) =>
            if (j : ℕ) = 0 then max H (c * tau t h z) else z := by
      rw [hΘeval (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z)]
      have hinner :
          (fun i : Fin (Φ.p 0) =>
              Θ₁.eval (fun k : Fin (Θ₁.p 0) =>
                  (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z)
                    (Fin.cast hΘp0.symm k)) (Fin.cast hcompat.symm i)) =
            fun i : Fin (Φ.p 0) =>
              if (i : ℕ) = 0 then H else if (i : ℕ) = 1 then c * tau t h z else z := by
        have hy :
            (fun k : Fin (Θ₁.p 0) =>
                (fun i : Fin (Θ.p 0) => if (i : ℕ) = 0 then H else z)
                  (Fin.cast hΘp0.symm k)) =
              fun k : Fin (Θ₁.p 0) => if (k : ℕ) = 0 then H else z := by
          funext k
          have hk : ((Fin.cast hΘp0.symm k : Fin (Θ.p 0)) : ℕ) = (k : ℕ) :=
            hcastval hΘp0.symm k
          simp only [hk]
        rw [hy]
        funext i
        have hi3 : (i : ℕ) < 3 := by
          have hlt := i.isLt
          omega
        have hci : ((Fin.cast hcompat.symm i : Fin (Θ₁.p (Θ₁.D + 1))) : ℕ) = (i : ℕ) :=
          hcastval hcompat.symm i
        have hv := hval H z hH hz0 (Fin.cast hcompat.symm i)
        by_cases h0 : (i : ℕ) = 0
        · rw [if_pos h0]
          exact hv.1 (by rw [hci, h0])
        · by_cases h1 : (i : ℕ) = 1
          · rw [if_neg h0, if_pos h1]
            exact hv.2.1 (by rw [hci, h1])
          · rw [if_neg h0, if_neg h1]
            have h2 : (i : ℕ) = 2 := by omega
            exact hv.2.2 (by rw [hci, h2])
      rw [hinner]
      exact hΦeval H (c * tau t h z) z hz0
    have h1 := congrFun hmain (Fin.cast hΘpD i)
    rw [hcastcast hΘpD i] at h1
    simpa [hcastval hΘpD i] using h1
  have hmaxbas : ∀ a b : ℝ, max a b = a + relu (b - a) := by
    intro a b
    rcases le_total b a with hba | hab
    · rw [max_eq_left hba, show relu (b - a) = 0 from max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hab, show relu (b - a) = b - a from max_eq_left (by linarith)]
      ring
  refine ⟨Θ, ⟨⟨hΘD2, hΘw5⟩, hΘrho'⟩, hΘp0', hΘpD', ?_, ?_⟩
  · intro H z hH hz
    funext i
    rw [hpoint H z hH hz.1 i]
    by_cases h0 : (i : ℕ) = 0
    · simpa [h0] using hmaxbas H (c * tau t h z)
    · simp [h0]
  · intro H z hH hz i hi
    rw [hpoint H z hH hz.1 i]
    simp [hi]
  /- @proof-region region.root.4168f7860b3c end -/

end Statlib.Imported

