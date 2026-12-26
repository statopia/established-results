import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2465193458_94d7cfd1_8607ff77

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem multivariate_bernstein_c1_approx_unit_cube_4ba608ca : ∀ (d : ℕ) (g : DataSpace d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (ε : ℝ) (hε : 0 < ε),
    ∃ P : MvPolynomial (Fin d) ℝ,
      ∀ t : DataSpace d,
        (∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1) →
          |MvPolynomial.eval t P - g t| ≤ ε ∧
          ∀ a : Fin d,
            |pderiv (fun x : DataSpace d => MvPolynomial.eval x P) t a -
              pderiv g t a| ≤ ε := by
  /- @proof-region region.target-node.session.41f0a2a128b7a1fc begin -/
  intro d g hg ε hε
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨MvPolynomial.C (g (0 : DataSpace 0)), ?_⟩
    intro t _
    refine ⟨?_, ?_⟩
    · have ht : t = (0 : DataSpace 0) := Subsingleton.elim _ _
      rw [MvPolynomial.eval_C, ht]
      simp [hε.le]
    · intro a
      exact Fin.elim0 a
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hd1 : 1 ≤ d := hdpos
    let S : Set (DataSpace d) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
    have hcompact : IsCompact S := by
      change IsCompact {x : DataSpace d | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
      exact isCompact_pi_infinite (fun _ => CompactIccSpace.isCompact_Icc)
    have hcube0 : (0 : DataSpace d) ∈ S := by
      intro i
      exact ⟨le_rfl, zero_le_one⟩
    have hpair1 :
        ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞)
          (fun p : DataSpace d × DataSpace d => (fderiv ℝ g p.1) p.2) :=
      hg.contDiff_fderiv_apply (m := ((1 : ℕ∞) : WithTop ℕ∞)) (by
        exact_mod_cast (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have hfirst_cd (a : Fin d) :
        ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) (fun y : DataSpace d => pderiv g y a) := by
      have hmap :
          ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞)
            (fun y : DataSpace d => (y, (Pi.single a (1 : ℝ) : DataSpace d))) :=
        contDiff_id.prodMk contDiff_const
      simpa [pderiv] using hpair1.comp hmap
    have hsecond_cont (a b : Fin d) :
        Continuous (fun x : DataSpace d => pderiv (fun y : DataSpace d => pderiv g y a) x b) := by
      have hpair2 :
          ContDiff ℝ ((0 : ℕ∞) : WithTop ℕ∞)
            (fun p : DataSpace d × DataSpace d =>
              (fderiv ℝ (fun y : DataSpace d => pderiv g y a) p.1) p.2) :=
        (hfirst_cd a).contDiff_fderiv_apply (m := ((0 : ℕ∞) : WithTop ℕ∞)) (by simp)
      have hmap :
          ContDiff ℝ ((0 : ℕ∞) : WithTop ℕ∞)
            (fun x : DataSpace d => (x, (Pi.single b (1 : ℝ) : DataSpace d))) :=
        contDiff_id.prodMk contDiff_const
      have hcd :
          ContDiff ℝ ((0 : ℕ∞) : WithTop ℕ∞)
            (fun x : DataSpace d =>
              pderiv (fun y : DataSpace d => pderiv g y a) x b) := by
        simpa [pderiv] using hpair2.comp hmap
      exact hcd.continuous
    have hbound (a b : Fin d) :
        ∃ C : ℝ, ∀ x ∈ S,
          |pderiv (fun y : DataSpace d => pderiv g y a) x b| ≤ C := by
      obtain ⟨C, hC⟩ :=
        hcompact.exists_bound_of_continuousOn (hsecond_cont a b).continuousOn
      refine ⟨C, ?_⟩
      intro x hx
      simpa [Real.norm_eq_abs] using hC x hx
    let Cab : Fin d → Fin d → ℝ := fun a b => Classical.choose (hbound a b)
    have hCab (a b : Fin d) : ∀ x ∈ S,
        |pderiv (fun y : DataSpace d => pderiv g y a) x b| ≤ Cab a b :=
      Classical.choose_spec (hbound a b)
    let H : ℝ := ∑ a : Fin d, ∑ b : Fin d, Cab a b
    have hCab_nonneg (a b : Fin d) : 0 ≤ Cab a b :=
      le_trans (abs_nonneg _) (hCab a b (0 : DataSpace d) hcube0)
    have hH_nonneg : 0 ≤ H := by
      dsimp [H]
      exact Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => hCab_nonneg a b))
    have hsecond_bound :
        ∀ x : DataSpace d, (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) →
          ∀ a b : Fin d,
            |pderiv (fun y : DataSpace d => pderiv g y a) x b| ≤ H := by
      intro x hx a b
      have hinner : Cab a b ≤ ∑ b' : Fin d, Cab a b' :=
        Finset.single_le_sum (fun b' _ => hCab_nonneg a b') (Finset.mem_univ b)
      have houter : (∑ b' : Fin d, Cab a b') ≤ H := by
        dsimp [H]
        exact Finset.single_le_sum
          (fun a' _ => Finset.sum_nonneg (fun b' _ => hCab_nonneg a' b'))
          (Finset.mem_univ a)
      exact le_trans (hCab a b x hx) (le_trans hinner houter)
    let Cbig : ℝ := H * ((d : ℝ) ^ 2 / 8 + (d : ℝ) + 1)
    have hCbig_nonneg : 0 ≤ Cbig := by
      dsimp [Cbig]
      have hsq : 0 ≤ (d : ℝ) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      exact mul_nonneg hH_nonneg (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) (Cbig / ε))
    have hn2real : (2 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hn
    have hnC : Cbig / ε < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hn_ge_two_nat : 2 ≤ n := by exact_mod_cast (le_of_lt hn2real)
    have hCbig_lt_εn : Cbig < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hnC
      simpa [mul_comm] using this
    have hCbig_lt_εn2 : Cbig < ε * (n : ℝ) ^ 2 := by
      have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
          mul_nonneg (le_of_lt hn_pos) (by linarith)
        nlinarith
      have hεn : ε * (n : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hnn hε.le
      linarith
    let m : ℕ := n ^ 2
    have hm2 : 2 ≤ m := by
      dsimp [m]
      calc
        2 ≤ 2 * 2 := by norm_num
        _ ≤ n * n := Nat.mul_le_mul hn_ge_two_nat hn_ge_two_nat
        _ = n ^ 2 := by ring
    have hmcast : (m : ℝ) = (n : ℝ) ^ 2 := by simp [m]
    have hsqrtm : Real.sqrt (m : ℝ) = (n : ℝ) := by
      rw [hmcast]
      exact Real.sqrt_sq (le_of_lt hn_pos)
    have hCdiv : Cbig / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      exact hCbig_lt_εn
    have hvalue_bound : H * (d : ℝ) ^ 2 / (8 * (m : ℝ)) ≤ ε := by
      rw [hmcast]
      have hfrac_le : (d : ℝ) ^ 2 / 8 ≤ (d : ℝ) ^ 2 / 8 + (d : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
      have hA_le_Cbig : H * (d : ℝ) ^ 2 / 8 ≤ Cbig := by
        calc
          H * (d : ℝ) ^ 2 / 8 = H * ((d : ℝ) ^ 2 / 8) := by ring
          _ ≤ H * ((d : ℝ) ^ 2 / 8 + (d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hfrac_le hH_nonneg
          _ = Cbig := rfl
      have hA_div_lt : (H * (d : ℝ) ^ 2 / 8) / (n : ℝ) ^ 2 < ε := by
        rw [div_lt_iff₀ (sq_pos_of_pos hn_pos)]
        linarith
      calc
        H * (d : ℝ) ^ 2 / (8 * (n : ℝ) ^ 2) =
            (H * (d : ℝ) ^ 2 / 8) / (n : ℝ) ^ 2 := by ring
        _ ≤ ε := le_of_lt hA_div_lt
    have hderiv_bound :
        H / (m : ℝ) + H * (d : ℝ) / Real.sqrt (m : ℝ) ≤ ε := by
      rw [hmcast, Real.sqrt_sq (le_of_lt hn_pos)]
      have hHdivn_nonneg : 0 ≤ H / (n : ℝ) :=
        div_nonneg hH_nonneg (le_of_lt hn_pos)
      have hterm1 : H / (n : ℝ) ^ 2 ≤ H / (n : ℝ) := by
        have heq : H / (n : ℝ) ^ 2 = (H / (n : ℝ)) / (n : ℝ) := by ring
        rw [heq, div_le_iff₀ hn_pos]
        have hmul := mul_le_mul_of_nonneg_left hn_ge_one hHdivn_nonneg
        simpa using hmul
      have hH1d_le_Cbig : H * (1 + (d : ℝ)) ≤ Cbig := by
        have hle : 1 + (d : ℝ) ≤ (d : ℝ) ^ 2 / 8 + (d : ℝ) + 1 := by
          nlinarith [sq_nonneg (d : ℝ)]
        calc
          H * (1 + (d : ℝ)) ≤ H * ((d : ℝ) ^ 2 / 8 + (d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hle hH_nonneg
          _ = Cbig := rfl
      calc
        H / (n : ℝ) ^ 2 + H * (d : ℝ) / (n : ℝ)
            ≤ H / (n : ℝ) + H * (d : ℝ) / (n : ℝ) :=
              add_le_add hterm1 le_rfl
        _ = H * (1 + (d : ℝ)) / (n : ℝ) := by ring
        _ ≤ Cbig / (n : ℝ) :=
          div_le_div_of_nonneg_right hH1d_le_Cbig (le_of_lt hn_pos)
        _ ≤ ε := le_of_lt hCdiv
    obtain ⟨P, hval, hder⟩ :=
      multivariate_bernstein_c1_quantitative_estimate_94d7cfd1
        d hd1 g hg H hH_nonneg hsecond_bound m hm2
    refine ⟨P, ?_⟩
    intro t ht
    refine ⟨?_, ?_⟩
    · exact le_trans (hval t ht) hvalue_bound
    · intro a
      exact le_trans (hder a t ht) hderiv_bound
  /- @proof-region region.target-node.session.41f0a2a128b7a1fc end -/

end Statlib.Imported

