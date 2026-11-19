import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1778217769_ec273d37_6059b22c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_1a93333bc93e46888abb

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
theorem statopia_math_node_2274593907_eeab0c21 : ∀ (s : ℝ) (hs : 3 / 2 < s),
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin 1 → ℝ) → ℝ), LNN.holderClass 1 s 1 f →
        ∀ (K : ℕ), 1 ≤ K → ∀ (m : ℕ), m + 1 ≤ K →
          |f (LNN.gridVertex 1 (2 * K) (fun _ : Fin 1 => 2 * m + 1)) -
              (f (LNN.gridVertex 1 K (fun _ : Fin 1 => m)) +
                f (LNN.gridVertex 1 K (fun _ : Fin 1 => m + 1))) / 2|
            ≤ C * Real.rpow (K : ℝ) (-(min s 2)) := by
  /- @proof-region region.target-node.session.d340709d250baaeb begin -/
  intro s hs
  refine ⟨2, by norm_num, ?_⟩
  intro f hf K hK m hm
  obtain ⟨hcd, hbdd, hhoel⟩ := hf
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpt1 : LNN.gridVertex 1 K (fun _ : Fin 1 => m) = (fun _ : Fin 1 => (m : ℝ) / (K : ℝ)) := by
    funext j; simp [LNN.gridVertex]
  have hpt2 : LNN.gridVertex 1 K (fun _ : Fin 1 => m + 1) =
      (fun _ : Fin 1 => ((m : ℝ) + 1) / (K : ℝ)) := by
    funext j; simp [LNN.gridVertex]
  have hpt3 : LNN.gridVertex 1 (2 * K) (fun _ : Fin 1 => 2 * m + 1) =
      (fun _ : Fin 1 => (2 * (m : ℝ) + 1) / (2 * (K : ℝ))) := by
    funext j; simp [LNN.gridVertex]
  rw [hpt1, hpt2, hpt3]
  by_cases hs2 : s ≤ 2
  · have h1s : (1 : ℝ) < s := by linarith
    have hc2 : Int.ceil s = 2 := by
      refine le_antisymm ?_ ?_
      · exact Int.ceil_le.mpr hs2
      · have h1 : (1 : ℤ) < Int.ceil s := Int.lt_ceil.mpr (by push_cast; linarith)
        omega
    have hu : smoothOrder s = 1 := by
      have hle : Nat.ceil s ≤ 2 := Nat.ceil_le.mpr hs2
      have hlt : 1 < Nat.ceil s := Nat.lt_ceil.mpr (by push_cast; linarith)
      show Nat.ceil s - 1 = 1
      omega
    rw [hu] at hcd hbdd hhoel
    simp only [Nat.cast_one] at hcd hhoel
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have hmR : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hm
    have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hm)
    set A : ℝ := (m : ℝ) / (K : ℝ) with hA
    set B : ℝ := ((m : ℝ) + 1) / (K : ℝ) with hB
    set Cc : ℝ := (2 * (m : ℝ) + 1) / (2 * (K : ℝ)) with hC
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have hA1 : A ≤ 1 := by rw [hA, div_le_one hKpos]; exact hmK
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hB1 : B ≤ 1 := by rw [hB, div_le_one hKpos]; exact hmR
    have hC0 : 0 ≤ Cc := by rw [hC]; positivity
    have hC1 : Cc ≤ 1 := by
      rw [hC, div_le_one (by positivity : (0:ℝ) < 2 * (K:ℝ))]
      linarith
    have hAC : A < Cc := by
      rw [hA, hC]; field_simp; linarith
    have hCB : Cc < B := by
      rw [hB, hC]; field_simp; linarith
    have hba : B - A = 1 / (K:ℝ) := by rw [hA, hB]; field_simp; ring
    have hca : Cc - A = 1 / (2 * (K:ℝ)) := by rw [hA, hC]; field_simp; ring
    have hbc : B - Cc = 1 / (2 * (K:ℝ)) := by rw [hB, hC]; field_simp; ring
    have hmid : Cc = (A + B) / 2 := by rw [hA, hB, hC]; field_simp; ring
    let F : ℝ → ℝ := fun t => f (fun _ : Fin 1 => t)
    change |F Cc - (F A + F B) / 2| ≤ 2 * (K:ℝ).rpow (-(min s 2))
    have hcube_eq : cube 1 = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0:ℝ) 1) := rfl
    have huniqOn : UniqueDiffOn ℝ (cube 1) := by
      rw [hcube_eq]
      exact UniqueDiffOn.pi (fun i _ => uniqueDiffOn_Icc zero_lt_one)
    have hmem_of : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun _ : Fin 1 => t) ∈ cube 1 := by
      intro t ht0 ht1
      rw [hcube_eq, Set.mem_pi]
      intro i _
      exact ⟨ht0, ht1⟩
    have hnhds_of : ∀ t : ℝ, 0 < t → t < 1 → cube 1 ∈ nhds (fun _ : Fin 1 => t) := by
      intro t ht0 ht1
      have hpre : (fun y : Fin 1 → ℝ => y 0) ⁻¹' Set.Icc (0:ℝ) 1 = cube 1 := by
        rw [hcube_eq]
        ext y
        simp [Pi.le_def, Fin.forall_fin_one]
      rw [← hpre]
      exact (continuous_apply (0 : Fin 1)).continuousAt.preimage_mem_nhds (Icc_mem_nhds ht0 ht1)
    have hsb : (stdBasis (0 : Fin 1) : Fin 1 → ℝ) = (fun _ : Fin 1 => (1:ℝ)) := by
      funext k
      fin_cases k
      simp [stdBasis]
    have hdir : dirList 1 (fun _ : Fin 1 => (1:ℕ)) = [(0 : Fin 1)] := by
      first | decide | simp [dirList]
    have hmd : ∀ x : Fin 1 → ℝ, multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f x
        = fderivWithin ℝ f (cube 1) x (fun _ : Fin 1 => (1:ℝ)) := by
      intro x
      simp only [multiDeriv, hdir, iterPartials, partialWithin, hsb]
    have hbridge : ∀ t ∈ Set.Ioo (0:ℝ) 1,
        HasDerivAt F (fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => (1:ℝ))) t := by
      intro t ht
      obtain ⟨ht0, ht1⟩ := ht
      have hxmem : (fun _ : Fin 1 => t) ∈ cube 1 := hmem_of t ht0.le ht1.le
      have hnhds : cube 1 ∈ nhds (fun _ : Fin 1 => t) := hnhds_of t ht0 ht1
      have huniq : UniqueDiffWithinAt ℝ (cube 1) (fun _ : Fin 1 => t) :=
        huniqOn.uniqueDiffWithinAt hxmem
      have hcdAt : ContDiffAt ℝ (1 : WithTop ℕ∞) f (fun _ : Fin 1 => t) := hcd.contDiffAt hnhds
      have hdiffAt : DifferentiableAt ℝ f (fun _ : Fin 1 => t) := hcdAt.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun u : ℝ => (fun _ : Fin 1 => u)) (fun _ : Fin 1 => (1:ℝ)) t := by
        rw [hasDerivAt_pi]
        intro i
        exact hasDerivAt_id t
      have hcomp : HasDerivAt F (fderiv ℝ f (fun _ : Fin 1 => t) (fun _ : Fin 1 => (1:ℝ))) t :=
        HasFDerivAt.comp_hasDerivAt t hdiffAt.hasFDerivAt hline
      have hFdw : fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => t) = fderiv ℝ f (fun _ : Fin 1 => t) :=
        fderivWithin_eq_fderiv huniq hdiffAt
      rw [hFdw]
      exact hcomp
    have hcont : ContinuousOn F (Set.Icc (0:ℝ) 1) := by
      have hline_cont : ContinuousOn (fun t : ℝ => (fun _ : Fin 1 => t)) (Set.Icc (0:ℝ) 1) :=
        (continuous_pi (fun _ => continuous_id)).continuousOn
      have hline_maps : Set.MapsTo (fun t : ℝ => (fun _ : Fin 1 => t)) (Set.Icc (0:ℝ) 1) (cube 1) :=
        fun t ht => hmem_of t ht.1 ht.2
      exact ContinuousOn.comp hcd.continuousOn hline_cont hline_maps
    have hcont_ac : ContinuousOn F (Set.Icc A Cc) :=
      hcont.mono (fun x hx => ⟨le_trans hA0 hx.1, le_trans hx.2 hC1⟩)
    have hcont_cb : ContinuousOn F (Set.Icc Cc B) :=
      hcont.mono (fun x hx => ⟨le_trans hC0 hx.1, le_trans hx.2 hB1⟩)
    have hmvt1 : ∀ x ∈ Set.Ioo A Cc,
        HasDerivAt F (fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => x) (fun _ : Fin 1 => (1:ℝ))) x :=
      fun x hx => hbridge x ⟨lt_of_le_of_lt hA0 hx.1, lt_of_lt_of_le hx.2 hC1⟩
    have hmvt2 : ∀ x ∈ Set.Ioo Cc B,
        HasDerivAt F (fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => x) (fun _ : Fin 1 => (1:ℝ))) x :=
      fun x hx => hbridge x ⟨lt_of_le_of_lt hC0 hx.1, lt_of_lt_of_le hx.2 hB1⟩
    obtain ⟨x1, hx1mem, hx1eq⟩ :=
      exists_hasDerivAt_eq_slope F
        (fun t => fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => (1:ℝ)))
        hAC hcont_ac hmvt1
    obtain ⟨x2, hx2mem, hx2eq⟩ :=
      exists_hasDerivAt_eq_slope F
        (fun t => fderivWithin ℝ f (cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => (1:ℝ)))
        hCB hcont_cb hmvt2
    have hne : (fun _ : Fin 1 => x1) ≠ (fun _ : Fin 1 => x2) := by
      intro h
      have h0 := congrFun h 0
      simp only at h0
      linarith [hx1mem.2, hx2mem.1]
    have hl2 : ∀ c : ℝ, euclidNorm (fun _ : Fin 1 => c) = |c| := by
      intro c
      simp [euclidNorm, Real.sqrt_sq_eq_abs]
    have hl2' : euclidNorm ((fun _ : Fin 1 => x1) - (fun _ : Fin 1 => x2)) = |x1 - x2| := by
      rw [show ((fun _ : Fin 1 => x1) - (fun _ : Fin 1 => x2)) = (fun _ : Fin 1 => (x1 - x2)) from rfl, hl2]
    have hdist : |x1 - x2| ≤ 1 / (K : ℝ) := by
      have hlt : x1 - x2 < 0 := by linarith [hx1mem.2, hx2mem.1]
      have hsub : x2 - x1 ≤ B - A := by linarith [hx1mem.1, hx2mem.2]
      rw [abs_of_neg hlt, ← hba]
      linarith
    have hholder : |multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
        multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2)|
        ≤ (1 / (K:ℝ)) ^ (s - 1) := by
      have h := hhoel (fun _ : Fin 1 => (1:ℕ)) (by simp)
        (fun _ : Fin 1 => x1)
        (hmem_of x1 (le_trans hA0 (le_of_lt hx1mem.1)) (le_trans (le_of_lt hx1mem.2) hC1))
        (fun _ : Fin 1 => x2)
        (hmem_of x2 (le_trans hC0 (le_of_lt hx2mem.1)) (le_trans (le_of_lt hx2mem.2) hB1)) hne
      rw [hl2'] at h
      have hrp : |x1 - x2| ^ (s - 1) ≤ (1 / (K : ℝ)) ^ (s - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) hdist (by linarith)
      calc |multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
              multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2)|
          ≤ 1 * |x1 - x2| ^ (s - 1) := h
        _ = |x1 - x2| ^ (s - 1) := by rw [one_mul]
        _ ≤ (1 / (K : ℝ)) ^ (s - 1) := hrp
    have hx1' : multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1)
        = (F Cc - F A) / (Cc - A) := by
      rw [hmd]
      exact hx1eq
    have hx2' : multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2)
        = (F B - F Cc) / (B - Cc) := by
      rw [hmd]
      exact hx2eq
    have hFA : F Cc - F A
        = multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) * (1 / (2 * (K:ℝ))) := by
      rw [hx1', hca]
      field_simp
    have hFB : F B - F Cc
        = multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2) * (1 / (2 * (K:ℝ))) := by
      rw [hx2', hbc]
      field_simp
    have hd : F Cc - (F A + F B) / 2
        = (multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
            multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2))
            * (1 / (2 * (K:ℝ))) / 2 := by
      have hd0 : F Cc - (F A + F B) / 2 = ((F Cc - F A) - (F B - F Cc)) / 2 := by ring
      rw [hd0, hFA, hFB]
      field_simp
    have hmain : |F Cc - (F A + F B) / 2| ≤ (1 / (4 * (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1) := by
      rw [hd]
      have habs : |(multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
            multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2))
            * (1 / (2 * (K:ℝ))) / 2|
          = |multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
              multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2)|
              * (1 / (2 * (K:ℝ))) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * (K:ℝ)))]
      rw [habs]
      calc |multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x1) -
              multiDeriv 1 (cube 1) (fun _ : Fin 1 => (1:ℕ)) f (fun _ : Fin 1 => x2)|
              * (1 / (2 * (K:ℝ))) / 2
          ≤ (1 / (K:ℝ)) ^ (s - 1) * (1 / (2 * (K:ℝ))) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hholder (by positivity)
        _ = (1 / (4 * (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1) := by
            field_simp
            norm_num
    have hfin : (1 / (4 * (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1) ≤ 2 * (K:ℝ).rpow (-(min s 2)) := by
      rw [show min s 2 = s from min_eq_left hs2]
      have hrw : (K:ℝ).rpow (-s) = (1 / (K:ℝ)) ^ s := by
        rw [show (K:ℝ).rpow (-s) = (K:ℝ) ^ (-s) from rfl, Real.rpow_neg_eq_inv_rpow, one_div]
      have hsplit : (1 / (K:ℝ)) ^ (s - 1) * (1 / (K:ℝ)) = (1 / (K:ℝ)) ^ s := by
        have hxne : (1 / (K:ℝ)) ≠ 0 := ne_of_gt (by positivity : (0:ℝ) < 1 / (K:ℝ))
        conv_rhs => rw [show s = (s - 1) + ((1:ℕ) : ℝ) from by push_cast; ring]
        rw [Real.rpow_add_natCast hxne, pow_one]
      rw [hrw, ← hsplit]
      have hx : 0 ≤ (1 / (K:ℝ)) ^ (s - 1) := Real.rpow_nonneg (by positivity) _
      have hle : 1 / (4 * (K:ℝ)) ≤ 2 * (1 / (K:ℝ)) := by
        have e1 : 1 / (4 * (K:ℝ)) = (1 / 4) / (K:ℝ) := by field_simp
        have e2 : 2 * (1 / (K:ℝ)) = (2 : ℝ) / (K:ℝ) := by ring
        rw [e1, e2]
        exact div_le_div_of_nonneg_right (by norm_num) hKpos.le
      calc (1 / (4 * (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1)
          ≤ (2 * (1 / (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1) := mul_le_mul_of_nonneg_right hle hx
        _ = 2 * ((1 / (K:ℝ)) ^ (s - 1) * (1 / (K:ℝ))) := by ring
    calc |F Cc - (F A + F B) / 2| ≤ (1 / (4 * (K:ℝ))) * (1 / (K:ℝ)) ^ (s - 1) := hmain
      _ ≤ 2 * (K:ℝ).rpow (-(min s 2)) := hfin
  · push_neg at hs2
    have hd2 := statopia_math_node_1778217769_ec273d37 s hs2 f ⟨hcd, hbdd, hhoel⟩ K hK m hm
    have hrs : min s 2 = 2 := min_eq_right (le_of_lt hs2)
    have hgoal : |f (fun _ : Fin 1 => (2 * (m : ℝ) + 1) / (2 * (K : ℝ))) -
        (f (fun _ : Fin 1 => (m : ℝ) / (K : ℝ)) + f (fun _ : Fin 1 => ((m : ℝ) + 1) / (K : ℝ))) / 2|
        ≤ Real.rpow (K : ℝ) (-2) := by
      simpa [hpt1, hpt2, hpt3] using hd2
    rw [hrs]
    calc |f (fun _ : Fin 1 => (2 * (m : ℝ) + 1) / (2 * (K : ℝ))) -
            (f (fun _ : Fin 1 => (m : ℝ) / (K : ℝ)) + f (fun _ : Fin 1 => ((m : ℝ) + 1) / (K : ℝ))) / 2|
        ≤ Real.rpow (K : ℝ) (-2) := hgoal
      _ ≤ 2 * Real.rpow (K : ℝ) (-2) := by
          have hnon : 0 ≤ Real.rpow (K : ℝ) (-2) := Real.rpow_nonneg (le_of_lt hKpos) _
          linarith
  /- @proof-region region.target-node.session.d340709d250baaeb end -/

end

end Statlib.Imported

