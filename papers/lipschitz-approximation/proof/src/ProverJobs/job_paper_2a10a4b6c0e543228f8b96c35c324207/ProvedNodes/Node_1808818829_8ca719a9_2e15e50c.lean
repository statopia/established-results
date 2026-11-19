import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_847217786_f4b1b399_e0d790f6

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
theorem statopia_math_node_1808818829_8ca719a9 : ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hgamma : 0 < gamma),
    ∃ B : ℝ,
      0 < B ∧
        Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
            p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} =>
          ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma) ∧
        (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
            p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
          ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma) ≤ B := by
  /- @proof-region region.target-node.session.5438e1c4b2d68c60 begin -/
  intro d hd gamma hgamma
  set a : ℝ := (2:ℝ)^(-gamma) with ha
  have ha_pos : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-gamma)
  have ha_lt1 : a < 1 := by
    rw [ha, Real.rpow_lt_one_iff_of_pos (show (0:ℝ) < 2 by norm_num)]
    left
    exact ⟨by norm_num, by linarith⟩
  have ha0 : 0 ≤ a := le_of_lt ha_pos
  have ha_le1 : a ≤ 1 := le_of_lt ha_lt1
  have hterm : ∀ l : ℕ, Real.rpow (hScale l) gamma = a ^ l := by
    intro l
    show (hScale l)^gamma = a ^ l
    have h1 : ((2:ℝ)^l)⁻¹ = (2:ℝ)^(-(l:ℝ)) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num) (l:ℝ)]
    have h2 : a^l = (2:ℝ)^((-gamma) * (l:ℝ)) := by
      rw [ha]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (show (0:ℝ) ≤ 2 by norm_num) (-gamma) (l:ℝ)]
    unfold hScale
    rw [h1, h2]
    rw [← Real.rpow_mul (show (0:ℝ) ≤ 2 by norm_num) (-(l:ℝ)) gamma]
    rw [show (-(l:ℝ)) * gamma = (-gamma) * (l:ℝ) by ring]
  set S : ℝ := (1 - a)⁻¹ with hS
  have h1a_pos : 0 < 1 - a := by linarith
  have hS_pos : 0 < S := by rw [hS]; exact inv_pos.mpr h1a_pos
  have ha_tsum : (∑' l : ℕ, a ^ l) = S := by
    rw [hS]; exact tsum_geometric_of_lt_one ha0 ha_lt1
  have ha_summable : Summable (fun l : ℕ => a ^ l) :=
    summable_geometric_of_lt_one ha0 ha_lt1
  have hgeo : Summable (fun x : ℕ => a ^ x) := summable_geometric_of_lt_one ha0 ha_lt1
  have key_summ : ∀ d : ℕ, Summable (fun lev : Fin d → ℕ => ∏ k, a ^ (lev k)) := by
    intro d
    induction d with
    | zero =>
      have hfun : (fun lev : Fin 0 → ℕ => ∏ k, a ^ (lev k)) = (fun _ => (1:ℝ)) := by
        funext lev; simp
      rw [hfun]
      exact (hasSum_single (fun i : Fin 0 => i.elim0)
        (fun b hb => absurd (funext (fun i => i.elim0)) hb)).summable
    | succ n ih =>
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => a ^ p.1 * ∏ k, a ^ (p.2 k)) :=
        statopia_math_node_847217786_f4b1b399 (fun x : ℕ => a ^ x) (fun g : Fin n → ℕ => ∏ k, a ^ (g k))
          (fun x => pow_nonneg ha0 x) (fun g => Finset.prod_nonneg (fun k _ => pow_nonneg ha0 (g k))) hgeo ih
      have hfe : (fun p : ℕ × (Fin n → ℕ) => a ^ p.1 * ∏ k, a ^ (p.2 k)) ∘ (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).symm
          = (fun lev : Fin (n+1) → ℕ => ∏ k, a ^ (lev k)) := by
        funext lev
        simp only [Function.comp_apply]
        rw [Fin.prod_univ_succ]
        rfl
      rw [← hfe]
      exact (Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).symm).mpr hprod
  have hw_nonneg : ∀ p : {p : Finset (Fin d) × (Fin d → ℕ) //
      p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
      0 ≤ ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma := by
    intro p
    exact Finset.prod_nonneg (fun k _ => (Real.rpow_pos_of_pos (by unfold hScale; positivity) gamma).le)
  refine ⟨max 1 ((∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
      p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
      ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma) + 1), ?hBpos, ?hsumm, ?hbound⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  · have hw_eq : ∀ p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
        ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma = ∏ k : Fin d, a ^ (p.1.2 k) := by
      intro p
      rw [Finset.prod_congr rfl (fun k _ => hterm (p.1.2 k))]
      exact Finset.prod_subset (f := fun k => a ^ (p.1.2 k)) (Finset.subset_univ _) (fun k _ hk => by show a ^ (p.1.2 k) = 1; rw [(p.2).2 k hk, pow_zero])
    have hf1 : Summable (fun _ : Finset (Fin d) => (1:ℝ)) := Summable.of_finite
    have hamb : Summable (fun q : Finset (Fin d) × (Fin d → ℕ) => ∏ k : Fin d, a ^ (q.2 k)) := by
      have h := statopia_math_node_847217786_f4b1b399 (fun _ : Finset (Fin d) => (1:ℝ))
        (fun lev : Fin d → ℕ => ∏ k, a ^ (lev k))
        (fun _ => zero_le_one) (fun lev => Finset.prod_nonneg (fun k _ => pow_nonneg ha0 (lev k)))
        hf1 (key_summ d)
      simpa using h
    have hsub : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => ∏ k : Fin d, a ^ (p.1.2 k)) := by
      have h := Summable.comp_injective (f := fun q : Finset (Fin d) × (Fin d → ℕ) => ∏ k : Fin d, a ^ (q.2 k)) hamb (Subtype.val_injective (p := fun q : Finset (Fin d) × (Fin d → ℕ) => q.1.Nonempty ∧ ∀ k : Fin d, k ∉ q.1 → q.2 k = 0))
      simpa using h
    rw [show (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) gamma) = (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => ∏ k : Fin d, a ^ (p.1.2 k)) from funext hw_eq]
    exact hsub
  · exact le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (le_max_right 1 _)
  /- @proof-region region.target-node.session.5438e1c4b2d68c60 end -/

end

end Statlib.Imported

