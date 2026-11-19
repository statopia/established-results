import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_100930184_83bdf6d4_50f51d0a

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1778217769_ec273d37 : ∀ (s : ℝ) (hs : 2 < s) (f : (Fin 1 → ℝ) → ℝ) (hf : LNN.holderClass 1 s 1 f)
    (K : ℕ) (hK : 1 ≤ K) (m : ℕ) (hm : m + 1 ≤ K),
    |f (gridVertex 1 (2 * K) (fun _ : Fin 1 => 2 * m + 1)) -
        (f (gridVertex 1 K (fun _ : Fin 1 => m)) +
          f (gridVertex 1 K (fun _ : Fin 1 => m + 1))) / 2|
      ≤ Real.rpow (K : ℝ) (-2) := by
  /- @proof-region region.target-node.session.4e1a5bffc1827e18 begin -/
  intro s hs f hf K hK m hm
  have hceil : 3 ≤ Nat.ceil s := by
    have h2 : (2 : ℝ) < (Nat.ceil s : ℝ) := lt_of_lt_of_le hs (Nat.le_ceil s)
    have h2' : 2 < Nat.ceil s := by exact_mod_cast h2
    omega
  have hsmo : 2 ≤ smoothOrder s := by unfold smoothOrder; omega
  have hcont : ContDiffOn ℝ (2 : WithTop ℕ∞) f (cube 1) := hf.1.of_le (by exact_mod_cast hsmo)
  have hb1 : ∀ x ∈ cube 1, |multiDeriv 1 (cube 1) (fun _ : Fin 1 => 1) f x| ≤ 1 := by
    intro x hx
    exact hf.2.1 (fun _ => 1) (by simp; omega) x hx
  have hb2 : ∀ x ∈ cube 1, |multiDeriv 1 (cube 1) (fun _ : Fin 1 => 2) f x| ≤ 1 := by
    intro x hx
    exact hf.2.1 (fun _ => 2) (by simp; omega) x hx
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h : (0 : ℕ) < K := by omega
    exact_mod_cast h
  set A : ℝ := (m : ℝ) / (K : ℝ) with hAdef
  set C : ℝ := ((2 * m + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) with hCdef
  set B : ℝ := ((m + 1 : ℕ) : ℝ) / (K : ℝ) with hBdef
  have hA_nn : 0 ≤ A := by
    rw [hAdef]; exact div_nonneg (by positivity) (le_of_lt hKpos)
  have hB_le : B ≤ 1 := by
    rw [hBdef, div_le_one hKpos]; exact_mod_cast hm
  have hCmid : C = (A + B) / 2 := by
    rw [hAdef, hBdef, hCdef]; push_cast; field_simp; ring
  set γ : ℝ → (Fin 1 → ℝ) := fun t => fun _ => t with hγ
  set G : ℝ → ℝ := fun t => fderivWithin ℝ f (cube 1) (γ t) (fun _ : Fin 1 => 1) with hG
  set h : ℝ := 1 / (K : ℝ) with hhdef
  have hhpos : 0 < h := by rw [hhdef]; exact div_pos one_pos hKpos
  have hAB : B - A = h := by
    rw [hAdef, hBdef, hhdef]; push_cast; field_simp; ring
  have hCA : C - A = h / 2 := by
    rw [hAdef, hCdef, hhdef]; push_cast; field_simp; ring
  have hBC : B - C = h / 2 := by
    rw [hBdef, hCdef, hhdef]; push_cast; field_simp; ring
  have hAleB : A ≤ B := by linarith [hAB, hhpos]
  have hAC : A ≤ C := by rw [hCmid]; linarith
  have hCB : C ≤ B := by rw [hCmid]; linarith
  have hgridC : gridVertex 1 (2 * K) (fun _ : Fin 1 => 2 * m + 1) = γ C := by
    funext j; simp [gridVertex, hγ, hCdef]
  have hgridA : gridVertex 1 K (fun _ : Fin 1 => m) = γ A := by
    funext j; simp [gridVertex, hγ, hAdef]
  have hgridB : gridVertex 1 K (fun _ : Fin 1 => m + 1) = γ B := by
    funext j; simp [gridVertex, hγ, hBdef]
  have hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |G u - G v| ≤ |u - v| := by
    intro u hu v hv
    simpa only [hG, hγ] using (statopia_math_node_100930184_83bdf6d4 s hs f hf).1 u hu v hv
  have hMVT1 : ∃ ξ₁ : ℝ, ξ₁ ∈ Set.Ioo A C ∧ f (γ C) - f (γ A) = (C - A) * G ξ₁ := by
    have hAltC : A < C := by linarith [hCA, hhpos]
    have hmapsAC : Set.MapsTo (fun t : ℝ => fun _ : Fin 1 => t) (Set.Icc A C) (cube 1) := by
      intro t ht
      rw [Set.mem_Icc] at ht
      rw [show cube 1 = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0:ℝ) 1) from rfl, Set.mem_pi]
      exact fun i _ => ⟨by linarith [hA_nn, ht.1], by linarith [ht.2, hCB, hB_le]⟩
    have hcontAC : ContinuousOn (fun r : ℝ => f (fun _ : Fin 1 => r)) (Set.Icc A C) := by
      have hcontγ : Continuous (fun t : ℝ => fun _ : Fin 1 => t) := continuous_pi (fun _ => continuous_id)
      simpa only [Function.comp_apply] using hcont.continuousOn.comp hcontγ.continuousOn hmapsAC
    have hderivAC : ∀ x ∈ Set.Ioo A C, HasDerivAt (fun r : ℝ => f (fun _ : Fin 1 => r)) (G x) x := by
      intro x hx
      rw [Set.mem_Ioo] at hx
      have hx01 : x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hA_nn, hx.1], by linarith [hx.2, hCB, hB_le]⟩
      have h2 := (statopia_math_node_100930184_83bdf6d4 s hs f hf).2 x hx01
      have hnbhd : Set.Icc (0:ℝ) 1 ∈ nhds x :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx01) Set.Ioo_subset_Icc_self
      have h3 : HasDerivAt (fun r : ℝ => f (fun _ : Fin 1 => r))
          (fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1)) x :=
        h2.hasDerivAt hnbhd
      simpa only [hG, hγ] using h3
    obtain ⟨ξ₁, hξ1mem, hξ1slope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => f (fun _ : Fin 1 => r)) G hAltC hcontAC hderivAC
    refine ⟨ξ₁, hξ1mem, ?_⟩
    have hne : (C - A) ≠ 0 := by linarith [hCA, hhpos]
    have hkey : f (fun _ : Fin 1 => C) - f (fun _ : Fin 1 => A) = (C - A) * G ξ₁ := by
      rw [hξ1slope]
      field_simp
    simpa only [hγ] using hkey
  have hMVT2 : ∃ ξ₂ : ℝ, ξ₂ ∈ Set.Ioo C B ∧ f (γ B) - f (γ C) = (B - C) * G ξ₂ := by
    have hCtB : C < B := by linarith [hBC, hhpos]
    have hmapsCB : Set.MapsTo (fun t : ℝ => fun _ : Fin 1 => t) (Set.Icc C B) (cube 1) := by
      intro t ht
      rw [Set.mem_Icc] at ht
      rw [show cube 1 = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0:ℝ) 1) from rfl, Set.mem_pi]
      exact fun i _ => ⟨by linarith [hA_nn, hAC, ht.1], by linarith [ht.2, hB_le]⟩
    have hcontCB : ContinuousOn (fun r : ℝ => f (fun _ : Fin 1 => r)) (Set.Icc C B) := by
      have hcontγ : Continuous (fun t : ℝ => fun _ : Fin 1 => t) := continuous_pi (fun _ => continuous_id)
      simpa only [Function.comp_apply] using hcont.continuousOn.comp hcontγ.continuousOn hmapsCB
    have hderivCB : ∀ x ∈ Set.Ioo C B, HasDerivAt (fun r : ℝ => f (fun _ : Fin 1 => r)) (G x) x := by
      intro x hx
      rw [Set.mem_Ioo] at hx
      have hx01 : x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hA_nn, hAC, hx.1], by linarith [hx.2, hB_le]⟩
      have h2 := (statopia_math_node_100930184_83bdf6d4 s hs f hf).2 x hx01
      have hnbhd : Set.Icc (0:ℝ) 1 ∈ nhds x :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx01) Set.Ioo_subset_Icc_self
      have h3 : HasDerivAt (fun r : ℝ => f (fun _ : Fin 1 => r))
          (fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1)) x :=
        h2.hasDerivAt hnbhd
      simpa only [hG, hγ] using h3
    obtain ⟨ξ₂, hξ2mem, hξ2slope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => f (fun _ : Fin 1 => r)) G hCtB hcontCB hderivCB
    refine ⟨ξ₂, hξ2mem, ?_⟩
    have hne : (B - C) ≠ 0 := by linarith [hBC, hhpos]
    have hkey : f (fun _ : Fin 1 => B) - f (fun _ : Fin 1 => C) = (B - C) * G ξ₂ := by
      rw [hξ2slope]
      field_simp
    simpa only [hγ] using hkey
  obtain ⟨ξ₁, hξ1mem, hξ1eq⟩ := hMVT1
  obtain ⟨ξ₂, hξ2mem, hξ2eq⟩ := hMVT2
  obtain ⟨hAξ1, hξ1C⟩ := Set.mem_Ioo.mp hξ1mem
  obtain ⟨hCξ2, hξ2B⟩ := Set.mem_Ioo.mp hξ2mem
  have hξ1Icc : ξ₁ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  have hξ2Icc : ξ₂ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  have hLipApply : |G ξ₁ - G ξ₂| ≤ |ξ₁ - ξ₂| := hLip ξ₁ hξ1Icc ξ₂ hξ2Icc
  have hξdiff : |ξ₁ - ξ₂| ≤ h := by
    have hlt : ξ₁ - ξ₂ < 0 := by linarith
    rw [abs_of_neg hlt]
    have hle : ξ₂ - ξ₁ ≤ h := by rw [← hAB]; linarith
    linarith
  have hd : f (γ C) - (f (γ A) + f (γ B)) / 2 = (h / 4) * (G ξ₁ - G ξ₂) := by
    have e1 : f (γ A) = f (γ C) - (C - A) * G ξ₁ := by linarith [hξ1eq]
    have e2 : f (γ B) = f (γ C) + (B - C) * G ξ₂ := by linarith [hξ2eq]
    rw [e1, e2, hCA, hBC]; ring
  have hh4 : 0 ≤ h / 4 := by linarith
  have hd_bound : |(h / 4) * (G ξ₁ - G ξ₂)| ≤ h ^ 2 := by
    rw [abs_mul, abs_of_nonneg hh4]
    calc (h / 4) * |G ξ₁ - G ξ₂| ≤ (h / 4) * |ξ₁ - ξ₂| :=
            mul_le_mul_of_nonneg_left hLipApply hh4
      _ ≤ (h / 4) * h := mul_le_mul_of_nonneg_left hξdiff hh4
      _ = h ^ 2 / 4 := by ring
      _ ≤ h ^ 2 := by nlinarith [sq_nonneg h]
  have hfinal : h ^ 2 = Real.rpow (K : ℝ) (-2) := by
    rw [hhdef, div_pow, one_pow, one_div]
    have hnat : Real.rpow (K : ℝ) (2 : ℝ) = (K : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (K : ℝ) 2
    have hrp : Real.rpow (K : ℝ) (-2) = (Real.rpow (K : ℝ) (2 : ℝ))⁻¹ := Real.rpow_neg hKpos.le 2
    rw [hrp, ← hnat]
  rw [hgridC, hgridA, hgridB, hd]
  calc |(h / 4) * (G ξ₁ - G ξ₂)| ≤ h ^ 2 := hd_bound
    _ = Real.rpow (K : ℝ) (-2) := hfinal



  /- @proof-region region.target-node.session.4e1a5bffc1827e18 end -/

end

end Statlib.Imported

