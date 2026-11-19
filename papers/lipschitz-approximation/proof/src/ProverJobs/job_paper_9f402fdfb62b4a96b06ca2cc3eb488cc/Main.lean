import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ExternalNodes.Node_c8f48f6e9a3b4ae9b654
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ExternalNodes.Node_cc4e1aa7f2124cc4b7de
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_9f402fdfb62b4a96b06ca2cc3eb488cc :
    ∀ D : ℕ, 1 ≤ D → ∃ Θ : SSNNRep D 9 (3 * Real.sqrt (2 * Real.exp 1)),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |Θ.toFun x y - x * y| ≤ 6 * (2 : ℝ) ^ (-(2 * (D : ℤ)))) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        Θ.toFun x y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, Θ.toFun 0 y = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Θ.toFun x 0 = 0)
:= by
  /- @proof-region region.root.a81c971a5b90 begin -/
  intro D hD
  obtain ⟨Θ₁, hout, hdim0, hwidth, heval, hrho1⟩ := statopia_math_node_2783067670_1a5aea03 D hD
  obtain ⟨⟨hAeval, hBeval⟩, hmA, hmb, hsqsum, hlnA, hlnB, hrhoA, hrhoB⟩ :=
    statopia_math_node_700320615_79ef59f1
  let Afun : ℕ → ℕ → ℝ := fun i j =>
    if j = 0 then (if i = 2 then 0 else 1 / 2) else (if i = 1 then 0 else 1 / 2)
  let Bfun : ℕ → ℝ := fun j => if j = 0 then 2 else -2
  let TA : Net 0 :=
    ⟨fun l => if l = 0 then 2 else 3, fun l i j => if l = 0 then Afun i.val j.val else 0,
      fun _ _ => 0⟩
  let TB : Net 0 :=
    ⟨fun l => if l = 0 then 3 else 1, fun l i j => if l = 0 then Bfun j.val else 0,
      fun _ _ => 0⟩
  have hA0 : TA.dim 0 = 2 := by simp [TA]
  have hA1 : TA.dim 1 = 3 := by simp [TA]
  have hB0 : TB.dim 0 = 3 := by simp [TB]
  have hB1 : TB.dim 1 = 1 := by simp [TB]
  obtain ⟨Ψ, hΨ0, hΨ3, hΨdim, hΨw9, hΨeval, hΨln, hΨrho⟩ :=
    statopia_math_node_3590259300_333b41f4 D hD Θ₁ hdim0 hout hwidth
  obtain ⟨Theta, hTheta0, hTheta1, hThetaDim, hThetaEval, hThetaRho⟩ :=
    statopia_math_node_2549016444_25651b98 D hD TA hA0 hA1 Ψ hΨ0 hΨ3 TB hB0 hB1
  have hwid : ∀ l, l ≤ D + 1 → Theta.dim l ≤ 9 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hp
    · subst h0
      rw [hTheta0]
      norm_num
    · rcases eq_or_lt_of_le hl with hDl | hDl
      · rw [hDl, hTheta1]
        norm_num
      · rw [hThetaDim l hp (Nat.lt_succ_iff.mp hDl)]
        exact hΨw9 l hl
  have hrhoΨ1 : rho Ψ ≤ Real.sqrt (2 * Real.exp 1) := le_trans hΨrho hrho1
  have hrhoTA : rho TA = Real.sqrt 3 / 2 := hrhoA
  have hrhoTB : rho TB = 2 * Real.sqrt 3 := hrhoB
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrho : rho Theta ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
    refine le_trans hThetaRho ?_
    have hmid : (2 * Real.sqrt 3) * rho Ψ * (Real.sqrt 3 / 2) = 3 * rho Ψ := by
      have e : 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 := by
        rw [show 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 by ring]
        exact hsq3
  
      calc (2 * Real.sqrt 3) * rho Ψ * (Real.sqrt 3 / 2)
          = (2 * Real.sqrt 3 * (Real.sqrt 3 / 2)) * rho Ψ := by ring
        _ = 3 * rho Ψ := by rw [e]
    rw [hrhoTB, hrhoTA, hmid]
    exact mul_le_mul_of_nonneg_left hrhoΨ1 (by norm_num)
  let Θ : SSNNRep D 9 (3 * Real.sqrt (2 * Real.exp 1)) :=
    ⟨Theta, hTheta0, hTheta1, hwid, hrho⟩
  let f : ℝ → ℝ := fun t => Θ₁.eval (fun _ : Fin (Θ₁.dim 0) => t) (Fin.cast hout.symm (0 : Fin 1))
  have hf_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t = PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp D t := by
    intro t ht
    exact heval t ht
  have hdyd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t - t ^ 2 =
        (PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D) ^ 2 *
            Int.fract (t / PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D) *
          (1 - Int.fract (t / PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D)) := by
    intro t ht
    rw [hf_eq t ht]
    exact PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.paper_fa835b70b2ff4a0ea67643c5379a4f0c D (by omega) t ht.1 ht.2
  have hδ : PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D = (2 : ℝ) ^ (-(D : ℤ)) := by
    simp [PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh]
  have hf_interp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t - t ^ 2 = ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 *
        (t / ((2 : ℝ) ^ (-(D : ℤ))) - ⌊t / ((2 : ℝ) ^ (-(D : ℤ)))⌋) *
        (1 - (t / ((2 : ℝ) ^ (-(D : ℤ))) - ⌊t / ((2 : ℝ) ^ (-(D : ℤ)))⌋)) := by
    intro t ht
    have h := hdyd t ht
    rw [hδ] at h
    simpa only [Int.fract] using h
  have hf_zero : f 0 = 0 := by
    have h := hf_interp 0 (by norm_num)
    simp at h
    linarith
  have hfr : ∀ a : ℝ, a - ⌊a⌋ = Int.fract a := by
    intro a
    have h := Int.floor_add_fract a
    linarith
  have hdydf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t - t ^ 2 = ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 * Int.fract (t / ((2 : ℝ) ^ (-(D : ℤ)))) *
        (1 - Int.fract (t / ((2 : ℝ) ^ (-(D : ℤ))))) := by
    intro t ht
    have h := hf_interp t ht
    simpa only [hfr] using h
  have hH1 : ∀ j : ℕ, j ≤ 2 ^ D → f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2 := by
    intro j hj
    have hNpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    have hNne : ((2 : ℝ) ^ D) ≠ 0 := ne_of_gt hNpos
    have hδN : ((2 : ℝ) ^ D)⁻¹ = (2 : ℝ) ^ (-(D : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have ht : (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [← div_eq_mul_inv]
      refine (div_le_one hNpos).mpr ?_
      have h1 : (j : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by exact_mod_cast hj
      rwa [Nat.cast_pow] at h1
    have h := hdydf _ ht
    rw [← hδN] at h
    have hq : (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ / ((2 : ℝ) ^ D)⁻¹ = (j : ℝ) := by field_simp
    have hz : Int.fract ((j : ℝ)) = 0 := by
      rw [Int.fract_eq_zero_iff]
      exact ⟨(j : ℤ), by push_cast; ring⟩
    rw [hq, hz] at h
    simp at h
    linarith
  have hH2 : ∀ j : ℕ, j < 2 ^ D → ∀ x : ℝ, (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < x →
      x < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f x = ((2 * (j : ℝ) + 1) * x) * ((2 : ℝ) ^ D)⁻¹ -
        ((j : ℝ) * ((j : ℝ) + 1)) * (((2 : ℝ) ^ D)⁻¹) ^ 2 := by
    intro j hj x hlt hgt
    have hNpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    have hNne : ((2 : ℝ) ^ D) ≠ 0 := ne_of_gt hNpos
    have hδN : ((2 : ℝ) ^ D)⁻¹ = (2 : ℝ) ^ (-(D : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have hxN : (j : ℝ) < x * (2 : ℝ) ^ D := by
      have h := mul_lt_mul_of_pos_right hlt hNpos
      rwa [mul_assoc, inv_mul_cancel₀ hNne, mul_one] at h
    have hxNj : x * (2 : ℝ) ^ D < (j : ℝ) + 1 := by
      have h := mul_lt_mul_of_pos_right hgt hNpos
      rwa [mul_assoc, inv_mul_cancel₀ hNne, mul_one] at h
    have hx0 : (0 : ℝ) ≤ x := by
      have hp : (0 : ℝ) ≤ (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ := by positivity
      linarith
    have hx1 : x ≤ 1 := by
      have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ D := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hj
        rw [Nat.cast_pow] at h1
        push_cast at h1
        exact h1
      have h2 : ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one hNpos).mpr hj1
      linarith
    have hdiv : x / ((2 : ℝ) ^ D)⁻¹ = x * (2 : ℝ) ^ D := by rw [div_inv_eq_mul]
    have hfrac : Int.fract (x / ((2 : ℝ) ^ D)⁻¹) = x * (2 : ℝ) ^ D - (j : ℝ) := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨(j : ℤ), by rw [hdiv]; push_cast; ring⟩⟩
    have h := hdydf x ⟨hx0, hx1⟩
    rw [← hδN] at h
    rw [hfrac] at h
    have halg : ((2 : ℝ) ^ D)⁻¹ ^ 2 * (x * (2 : ℝ) ^ D - (j : ℝ)) *
        (1 - (x * (2 : ℝ) ^ D - (j : ℝ))) =
        ((2 * (j : ℝ) + 1) * x) * ((2 : ℝ) ^ D)⁻¹ -
          ((j : ℝ) * ((j : ℝ) + 1)) * (((2 : ℝ) ^ D)⁻¹) ^ 2 - x ^ 2 := by
      field_simp
      ring
    linarith [h, halg]
  have hconv := PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Statlib.Imported.paper_6ba634bafaf74eaba7c25ea022b0c3b7 D (by omega) f hH1 hH2
  obtain ⟨hconvz, hconvrange, hconvexOn, hconvsub⟩ := hconv
  have hconv' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → f (a • x + b • y) ≤ a • f x + b • f y := hconvexOn.2
  have hf_conv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (t * u + (1 - t) * v) ≤ t * f u + (1 - t) * f v := by
    intro u hu v hv t ht
    have h := hconv' u hu v hv t (1 - t) ht.1 (by linarith [ht.2]) (by ring)
    simpa [smul_eq_mul] using h
  
  have hmain := statopia_math_node_2602917055_3f0227ea D hD f hf_zero hf_conv hf_interp
  simp only [] at hmain
  obtain ⟨hphi0, hphi0', hphinn, hphibnd, hphirange⟩ := hmain
  have hphi : ∀ x y : ℝ,
      Θ.toFun x y = 2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2) := by
    intro x y
    set v : Fin 2 → ℝ := fun j => if (j : ℕ) = 0 then x else y with hv
    set uu : Fin 3 → ℝ := fun i =>
      if (i : ℕ) = 0 then (x + y) / 2 else if (i : ℕ) = 1 then x / 2 else y / 2 with huu
    have hTA : ∀ j : Fin (Ψ.dim 0),
        TA.eval (fun i => v (Fin.cast hA0 i)) (Fin.cast (hΨ0.trans hA1.symm) j) =
          uu (Fin.cast hΨ0 j) := by
      intro j
      obtain ⟨k, rfl⟩ : ∃ k : Fin 3, j = Fin.cast hΨ0.symm k := ⟨Fin.cast hΨ0 j, by simp⟩
      rw [hAeval]
      fin_cases k <;> simp [v, uu] <;> ring
    have hfun : (fun j : Fin (Ψ.dim 0) =>
        TA.eval (fun i => v (Fin.cast hA0 i)) (Fin.cast (hΨ0.trans hA1.symm) j)) =
        fun j : Fin (Ψ.dim 0) => uu (Fin.cast hΨ0 j) := funext hTA
    have hPsi : ∀ i : Fin 3,
        Ψ.eval (fun j : Fin (Ψ.dim 0) => uu (Fin.cast hΨ0 j)) (Fin.cast hΨ3.symm i) = f (uu i) := by
      intro i
      exact hΨeval uu i
    have hTBarg : ∀ k : Fin (TB.dim 0),
        Ψ.eval (fun j : Fin (Ψ.dim 0) => uu (Fin.cast hΨ0 j))
            (Fin.cast (hB0.trans hΨ3.symm) k) = f (uu (Fin.cast hB0 k)) := by
      intro k
      have hk : Fin.cast (hB0.trans hΨ3.symm) k = Fin.cast hΨ3.symm (Fin.cast hB0 k) := by
        apply Fin.ext
        simp
      rw [hk]
      exact hPsi _
    have hstep1 : Θ.toFun x y =
        TB.eval (fun k => Ψ.eval
          (fun j => TA.eval (fun i => v (Fin.cast hA0 i)) (Fin.cast (hΨ0.trans hA1.symm) j))
          (Fin.cast (hB0.trans hΨ3.symm) k)) (Fin.cast hB1.symm (0 : Fin 1)) := hThetaEval v
    rw [hstep1, hfun, hBeval]
    simp only []
    simp only [hTBarg]
    simp [uu]
  refine ⟨Θ, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨hb1, hb2⟩ := hphibnd x hx y hy
    have hδ2 : ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
      rw [show -(2 * (D : ℤ)) = -(D : ℤ) + -(D : ℤ) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have habs : |Θ.toFun x y - x * y| =
        x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2)) := by
      rw [hphi x y,
        show 2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2) - x * y =
          -(x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2))) by ring,
        abs_neg, abs_of_nonneg hb1]
    rw [habs]
    calc x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2))
        ≤ ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 := hb2
      _ = (2 : ℝ) ^ (-(2 * (D : ℤ))) := hδ2
      _ ≤ 6 * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
          rw [← hδ2]
          linarith [sq_nonneg ((2 : ℝ) ^ (-(D : ℤ)))]
  · intro x hx y hy
    rw [hphi x y]
    exact hphirange x hx y hy
  · intro y hy
    have h := hphi 0 y
    rw [h] at *
    exact hphi0 y hy
  · intro x hx
    have h := hphi x 0
    rw [h] at *
    exact hphi0' x hx
  /- @proof-region region.root.a81c971a5b90 end -/

end Statlib.Imported

