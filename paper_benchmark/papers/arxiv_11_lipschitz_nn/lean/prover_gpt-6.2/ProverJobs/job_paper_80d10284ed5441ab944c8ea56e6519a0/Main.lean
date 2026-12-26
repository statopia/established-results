import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Vocabulary
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.ProvedNodes
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Base

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

theorem paper_80d10284ed5441ab944c8ea56e6519a0 (D : ℕ) (hD : 1 ≤ D) :
    ∃ phi : (Fin 2 → ℝ) → ℝ,
      phi ∈ SSNN 2 D 9 (3 * Real.sqrt (2 * Real.exp 1)) ∧
      sSup (Set.range (fun x : UnitCube 2 =>
        |phi (fun j => (x j : ℝ)) - (x 0 : ℝ) * (x 1 : ℝ)|)) ≤
          6 * (2 : ℝ) ^ (-(2 * (D : ℤ))) ∧
      (∀ x : UnitCube 2, phi (fun j => (x j : ℝ)) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → phi ![0, t] = 0 ∧ phi ![t, 0] = 0)
:= by
  /- @proof-region region.root.23f1f92bdaad begin -/
  let δ : ℝ := ((2 : ℝ) ^ D)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f : ℝ → ℝ := fun t => t ^ 2 + δ ^ 2 * Int.fract (t / δ) * (1 - Int.fract (t / δ))
  obtain ⟨N, hNwidth, hNnorm, hNval⟩ := square_relu_realization_79d23f71 D hD
  have hNval' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : N.eval ![t] = f t :=
    hNval t ht
  have hWidth (k : Fin (D + 2)) : N.p k.val ≤ 3 := by
    by_cases h0 : k.val = 0
    · rw [h0, N.inputWidth]; omega
    by_cases h1 : k.val = D + 1
    · rw [h1, N.outputWidth]; omega
    rw [hNwidth k.val (by omega) (by have := k.isLt; omega)]
  obtain ⟨M, hMwidth, hMnorm, hMval⟩ := three_copy_polarized_network_a483e051 D hD N hWidth
  refine ⟨M.eval, ⟨by omega, by positivity, M, hMwidth, ?_, rfl⟩, ?_⟩
  · exact hMnorm.trans (by linarith)
  have hEval (z : Fin 2 → ℝ) (hx : z 0 ∈ Set.Icc (0 : ℝ) 1)
      (hy : z 1 ∈ Set.Icc (0 : ℝ) 1) :
      M.eval z = 2 * f ((z 0 + z 1) / 2) - 2 * f (z 0 / 2) - 2 * f (z 1 / 2) := by
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    rw [hMval, hNval' _ ⟨by linarith, by linarith⟩,
      hNval' _ ⟨by linarith, by linarith⟩, hNval' _ ⟨by linarith, by linarith⟩]
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    let line : ℤ → ℝ → ℝ := fun m t => (2 * (m : ℝ) + 1) * δ * t - (m : ℝ) * ((m : ℝ) + 1) * δ ^ 2
    have hformula (t : ℝ) : f t = line ⌊t / δ⌋ t := by
      dsimp only [f, line, Int.fract]
      generalize h : (↑⌊t / δ⌋ : ℝ) = m
      field_simp [ne_of_gt hδ] <;> ring
    have hminor (m : ℤ) (t : ℝ) : line m t ≤ f t := by
      by_cases he : ⌊t / δ⌋ = m
      · rw [hformula t, he]
      have hout : t / δ < (m : ℝ) ∨ (m : ℝ) + 1 ≤ t / δ := by
        by_cases h : (m : ℝ) ≤ t / δ
        · right
          by_contra! hh
          exact he (Int.floor_eq_iff.mpr ⟨h, hh⟩)
        · exact Or.inl (lt_of_not_ge h)
      have hprod : 0 ≤ (t - (m : ℝ) * δ) * (t - ((m : ℝ) + 1) * δ) := by
        rcases hout with h | h
        · have h' : t ≤ (m : ℝ) * δ := ((div_le_iff₀ hδ).mp h.le)
          have h'' : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by linarith
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have h' : ((m : ℝ) + 1) * δ ≤ t := (le_div_iff₀ hδ).mp h
          have h'' : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by linarith
          exact mul_nonneg (by linarith) (by linarith)
      have herr : 0 ≤ δ ^ 2 * Int.fract (t / δ) * (1 - Int.fract (t / δ)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (Int.fract_nonneg _)) (by linarith [Int.fract_lt_one (t / δ)])
      dsimp only [line, f]
      nlinarith only [hprod, herr]
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    change f (a * x + b * y) ≤ a * f x + b * f y
    let m := ⌊(a * x + b * y) / δ⌋
    calc
      f (a * x + b * y) = line m (a * x + b * y) := hformula _
      _ = a * line m x + b * line m y := by
        dsimp only [line]
        linear_combination ((m : ℝ) * ((m : ℝ) + 1) * δ ^ 2) * hab
      _ ≤ a * f x + b * f y := add_le_add
        (mul_le_mul_of_nonneg_left (hminor m x) ha)
        (mul_le_mul_of_nonneg_left (hminor m y) hb)
  have hBounds (z : Fin 2 → ℝ) (hx : z 0 ∈ Set.Icc (0 : ℝ) 1)
      (hy : z 1 ∈ Set.Icc (0 : ℝ) 1) :
      M.eval z ∈ Set.Icc (max 0 (z 0 * z 1 - δ ^ 2)) (z 0 * z 1) := by
    rw [hEval z hx hy]
    exact polarized_square_deficit_715b0ed9 δ hδ f hconv (fun _ _ => rfl) _ _ hx hy
  have hp : δ ^ 2 = (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
    rw [zpow_neg]
    have hh : (2 : ℤ) * (D : ℤ) = ((D * 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hh, zpow_natCast, pow_mul, ← inv_pow]
  refine ⟨?_, ?_, ?_⟩
  · apply csSup_le
    · let x : UnitCube 2 := fun _ => ⟨0, by norm_num⟩
      exact ⟨_, x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hb := hBounds (fun j => (x j : ℝ)) (x 0).property (x 1).property
      have hl := (max_le_iff.mp hb.1).2
      change |(M.eval fun j => (x j : ℝ)) - (x 0 : ℝ) * (x 1 : ℝ)| ≤ _
      rw [abs_of_nonpos (sub_nonpos.mpr hb.2), ← hp]
      linarith [sq_nonneg δ]
  · intro x
    have hb := hBounds (fun j => (x j : ℝ)) (x 0).property (x 1).property
    exact ⟨(max_le_iff.mp hb.1).1, hb.2.trans
      (by
        have hx := (x 0).property
        have hy := (x 1).property
        simpa using mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 1))⟩
  · intro t ht
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hf0 : f 0 = 0 := by simp [f, Int.fract_zero]
    constructor
    · rw [hEval ![0, t] (by simpa using h0) (by simpa using ht)]
      simp [hf0]
    · rw [hEval ![t, 0] (by simpa using ht) (by simpa using h0)]
      simp [hf0]
  /- @proof-region region.root.23f1f92bdaad end -/

end Statlib.Imported
