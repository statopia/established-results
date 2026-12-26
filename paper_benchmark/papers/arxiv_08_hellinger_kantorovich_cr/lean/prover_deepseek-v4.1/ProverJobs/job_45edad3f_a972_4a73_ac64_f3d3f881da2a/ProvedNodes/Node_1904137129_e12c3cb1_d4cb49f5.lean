import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1579232676_d874dddc_5730a01e
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2693912359_b0f8740b_04f8b235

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
theorem countable_global_c1_dense_smooth_compact_e12c3cb1 : ∀ (d : ℕ),
    ∃ F : ℕ → DataSpace d → ℝ,
      (∀ m : ℕ, SmoothCompactSupport (F m)) ∧
      ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
        ∃ m : ℕ → ℕ,
          ∀ ε : ℝ, 0 < ε →
            ∃ N : ℕ,
              ∀ k : ℕ, N ≤ k →
                ∀ x : DataSpace d, ∀ a : Fin d,
                  |F (m k) x - f x| ≤ ε ∧
                  |pderiv (fun y : DataSpace d => F (m k) y - f y) x a| ≤ ε := by
  /- @proof-region region.target-node.session.4f285f7aef613538 begin -/
  intro d
  classical
  obtain ⟨χ, hχ⟩ := exists_smooth_compact_radial_cutoff_sequence_b0f8740b d
  let qfun : MvPolynomial (Fin d) ℚ → DataSpace d → ℝ :=
    fun P x => MvPolynomial.eval₂ (algebraMap ℚ ℝ) x P
  let α := Σ n : ℕ, MvPolynomial (Fin d) ℚ
  haveI hcount_alpha : Countable α := by
    dsimp [α]
    change Countable (Σ n : ℕ, ((Fin d →₀ ℕ) →₀ ℚ))
    infer_instance
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let F : ℕ → DataSpace d → ℝ := fun m x => χ (e m).1 x * qfun (e m).2 x
  have hq_smooth : ∀ P : MvPolynomial (Fin d) ℚ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (qfun P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
        simpa [qfun] using
          (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun _ : DataSpace d => algebraMap ℚ ℝ a))
    | add p q hp hq =>
        simpa [qfun, MvPolynomial.eval₂_add] using hp.add hq
    | mul_X p n hp =>
        simpa [qfun, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
          hp.mul (contDiff_apply ℝ ℝ n)
  refine ⟨F, ?_, ?_⟩
  · intro m
    dsimp [F]
    exact ⟨(hχ (e m).1).1.1.mul (hq_smooth (e m).2),
      (hχ (e m).1).1.2.mul_right⟩
  · intro f hf
    rcases hf with ⟨hfsmooth, hfcompact⟩
    have hsqrt_cont : Continuous (fun x : DataSpace d => Real.sqrt (euclidNormSq x)) := by
      unfold euclidNormSq
      continuity
    obtain ⟨Cball, hCball⟩ :=
      IsCompact.exists_bound_of_continuousOn hfcompact hsqrt_cont.continuousOn
    obtain ⟨n, hnC⟩ := exists_nat_ge (max Cball 0)
    have hχ_one_support : ∀ x : DataSpace d, f x ≠ 0 → χ n x = 1 := by
      intro x hx
      have hnonneg : 0 ≤ Real.sqrt (euclidNormSq x) := Real.sqrt_nonneg _
      have hxKf : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hx)
      have hleC : Real.sqrt (euclidNormSq x) ≤ Cball := by
        have hb := hCball x hxKf
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hb
      have hlen : Real.sqrt (euclidNormSq x) ≤ (n : ℝ) :=
        le_trans (le_trans hleC (le_max_left Cball 0)) hnC
      exact (hχ n).2.1 x hlen
    have hχf : ∀ x : DataSpace d, χ n x * f x = f x := by
      intro x
      by_cases hx : f x = 0
      · simp [hx]
      · rw [hχ_one_support x hx]
        ring
    let K : Set (DataSpace d) := tsupport (χ n)
    have hK : IsCompact K := (hχ n).1.2
    have hboundK : ∃ C : ℝ, ∀ x ∈ K,
        |χ n x| ≤ C ∧ ∀ a : Fin d, |pderiv (χ n) x a| ≤ C := by
      have hpd_cont : ∀ a : Fin d, Continuous (fun x : DataSpace d => pderiv (χ n) x a) := by
        intro a
        have hpair : Continuous
            (fun x : DataSpace d => (x, (Pi.single a (1 : ℝ) : DataSpace d))) :=
          continuous_id.prodMk continuous_const
        have hfda := (hχ n).1.1.continuous_fderiv_apply
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
        simpa [pderiv] using hfda.comp hpair
      let G : DataSpace d → ℝ :=
        fun x => |χ n x| + ∑ a : Fin d, |pderiv (χ n) x a|
      have hG_cont : Continuous G := by
        dsimp [G]
        apply Continuous.add
        · exact (hχ n).1.1.continuous.abs
        · apply continuous_finset_sum
          intro a _
          exact (hpd_cont a).abs
      obtain ⟨C, hC⟩ :=
        IsCompact.exists_bound_of_continuousOn hK hG_cont.continuousOn
      refine ⟨C, ?_⟩
      intro x hx
      have hsum_nonneg : 0 ≤ ∑ a : Fin d, |pderiv (χ n) x a| :=
        Finset.sum_nonneg (fun a _ => abs_nonneg _)
      have hG_nonneg : 0 ≤ G x := add_nonneg (abs_nonneg _) hsum_nonneg
      have hGle : G x ≤ C := by
        have hb := hC x hx
        simpa [Real.norm_eq_abs, abs_of_nonneg hG_nonneg] using hb
      have hχle : |χ n x| ≤ C := by
        have := abs_nonneg (χ n x)
        dsimp [G] at hGle
        linarith
      refine ⟨hχle, ?_⟩
      intro a
      have hterm : |pderiv (χ n) x a| ≤ ∑ b : Fin d, |pderiv (χ n) x b| :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun b : Fin d => |pderiv (χ n) x b|)
          (fun b _ => abs_nonneg _) (Finset.mem_univ a)
      have hxabs := abs_nonneg (χ n x)
      dsimp [G] at hGle
      linarith
    obtain ⟨Cχ, hCχ⟩ := hboundK
    let D : ℝ := max Cχ 0 + 1
    have hDpos : 0 < D := by
      dsimp [D]
      linarith [le_max_right Cχ 0]
    let δ : ℕ → ℝ := fun k => 1 / (4 * D * ((k : ℝ) + 1))
    have hδpos : ∀ k : ℕ, 0 < δ k := by
      intro k
      dsimp [δ]
      positivity
    let P : ℕ → MvPolynomial (Fin d) ℚ := fun k =>
      Classical.choose
        (c1_rational_polynomial_approximation_compact_d874dddc
          d f hfsmooth K hK (δ k) (hδpos k))
    have hP : ∀ k : ℕ, ∀ x ∈ K,
        |qfun (P k) x - f x| ≤ δ k ∧
        ∀ a : Fin d, |pderiv (qfun (P k)) x a - pderiv f x a| ≤ δ k := by
      intro k x hx
      dsimp [P]
      simpa [qfun] using
        (Classical.choose_spec
          (c1_rational_polynomial_approximation_compact_d874dddc
            d f hfsmooth K hK (δ k) (hδpos k)) x hx)
    let m : ℕ → ℕ := fun k => Classical.choose (he ⟨n, P k⟩)
    have hm : ∀ k : ℕ, e (m k) = ⟨n, P k⟩ := by
      intro k
      exact Classical.choose_spec (he ⟨n, P k⟩)
    have hglobal : ∀ (k : ℕ) (x : DataSpace d) (a : Fin d),
        |F (m k) x - f x| ≤ 1 / ((k : ℝ) + 1) ∧
        |pderiv (fun y : DataSpace d => F (m k) y - f y) x a| ≤ 1 / ((k : ℝ) + 1) := by
      intro k x a
      have hkden_pos : 0 < (k : ℝ) + 1 := by positivity
      have htarget_nonneg : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      have hFmk : ∀ y : DataSpace d, F (m k) y = χ n y * qfun (P k) y := by
        intro y
        simp [F, hm k]
      have hdiff_eq : (fun y : DataSpace d => F (m k) y - f y) =
          fun y : DataSpace d => χ n y * (qfun (P k) y - f y) := by
        funext y
        rw [hFmk y]
        calc
          χ n y * qfun (P k) y - f y
              = χ n y * qfun (P k) y - χ n y * f y := by rw [hχf y]
          _ = χ n y * (qfun (P k) y - f y) := by ring
      have hsupp_f_subset_K : ∀ y : DataSpace d, f y ≠ 0 → y ∈ K := by
        intro y hy
        have hχy : χ n y = 1 := hχ_one_support y hy
        apply subset_closure
        show χ n y ≠ 0
        rw [hχy]
        norm_num
      have hχ_zero : ∀ y : DataSpace d, y ∉ K → χ n y = 0 := by
        intro y hy
        by_contra hχy
        exact hy (subset_closure (show y ∈ Function.support (χ n) from hχy))
      have hχ_diff : Differentiable ℝ (χ n) :=
        (hχ n).1.1.differentiable (by simp)
      have hQ_diff : Differentiable ℝ (qfun (P k)) :=
        (hq_smooth (P k)).differentiable (by simp)
      have hf_diff : Differentiable ℝ f := hfsmooth.differentiable (by simp)
      have hprod_deriv :
          pderiv (fun y : DataSpace d => χ n y * (qfun (P k) y - f y)) x a =
            pderiv (χ n) x a * (qfun (P k) x - f x) +
              χ n x * (pderiv (qfun (P k)) x a - pderiv f x a) := by
        unfold pderiv
        change (fderiv ℝ (χ n * (fun y : DataSpace d => qfun (P k) y - f y)) x)
          (Pi.single a 1) = _
        have hg_diff : DifferentiableAt ℝ
            (fun y : DataSpace d => qfun (P k) y - f y) x :=
          (hQ_diff.sub hf_diff).differentiableAt
        rw [fderiv_mul (hχ_diff.differentiableAt) hg_diff]
        have hg_deriv :
            (fderiv ℝ (fun y : DataSpace d => qfun (P k) y - f y) x)
                (Pi.single a (1 : ℝ)) =
              (fderiv ℝ (qfun (P k)) x) (Pi.single a (1 : ℝ)) -
                (fderiv ℝ f x) (Pi.single a (1 : ℝ)) := by
          change (fderiv ℝ (qfun (P k) - f) x) (Pi.single a (1 : ℝ)) = _
          rw [fderiv_sub hQ_diff.differentiableAt hf_diff.differentiableAt]
          rfl
        simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          hg_deriv]
        ring
      have hCχ_le_D : Cχ ≤ D := by
        dsimp [D]
        linarith [le_max_left Cχ 0]
      have hχD : ∀ y : DataSpace d, y ∈ K → |χ n y| ≤ D := by
        intro y hy
        exact le_trans (hCχ y hy).1 hCχ_le_D
      have hpdχD : ∀ y : DataSpace d, y ∈ K → ∀ b : Fin d,
          |pderiv (χ n) y b| ≤ D := by
        intro y hy b
        exact le_trans ((hCχ y hy).2 b) hCχ_le_D
      have hDδ_eq : D * δ k = 1 / (4 * ((k : ℝ) + 1)) := by
        dsimp [δ]
        field_simp [hDpos.ne']
        try ring
      have hDδ_le : D * δ k ≤ 1 / ((k : ℝ) + 1) := by
        rw [hDδ_eq]
        have hquarter : 1 / (4 * ((k : ℝ) + 1)) =
            (1 / 4) * (1 / ((k : ℝ) + 1)) := by
          field_simp [hkden_pos.ne']
          try ring
        rw [hquarter]
        nlinarith [htarget_nonneg]
      have htwice_le : D * δ k + D * δ k ≤ 1 / ((k : ℝ) + 1) := by
        rw [hDδ_eq]
        calc
          1 / (4 * ((k : ℝ) + 1)) + 1 / (4 * ((k : ℝ) + 1))
              = (1 / 2) * (1 / ((k : ℝ) + 1)) := by
            field_simp [hkden_pos.ne']
            try ring
          _ ≤ 1 * (1 / ((k : ℝ) + 1)) := by
            nlinarith [htarget_nonneg]
          _ = 1 / ((k : ℝ) + 1) := by ring
      have hval_le : |F (m k) x - f x| ≤ 1 / ((k : ℝ) + 1) := by
        by_cases hxK : x ∈ K
        · have hQerr := (hP k x hxK).1
          have hχxle := hχD x hxK
          have hsub : χ n x * qfun (P k) x - f x =
              χ n x * (qfun (P k) x - f x) := by
            calc
              χ n x * qfun (P k) x - f x
                  = χ n x * qfun (P k) x - χ n x * f x := by rw [hχf x]
              _ = χ n x * (qfun (P k) x - f x) := by ring
          calc
            |F (m k) x - f x| = |χ n x * qfun (P k) x - f x| := by
              rw [hFmk x]
            _ = |χ n x * (qfun (P k) x - f x)| := by rw [hsub]
            _ = |χ n x| * |qfun (P k) x - f x| := by rw [abs_mul]
            _ ≤ D * δ k :=
              mul_le_mul hχxle hQerr (abs_nonneg _) (le_of_lt hDpos)
            _ ≤ 1 / ((k : ℝ) + 1) := hDδ_le
        · have hχx0 : χ n x = 0 := hχ_zero x hxK
          have hfx0 : f x = 0 := by
            by_contra hfx
            exact hxK (hsupp_f_subset_K x hfx)
          have hzero : F (m k) x - f x = 0 := by
            rw [hFmk x, hχx0, hfx0]
            ring
          rw [hzero, abs_zero]
          exact htarget_nonneg
      have hderiv_le :
          |pderiv (fun y : DataSpace d => F (m k) y - f y) x a| ≤
            1 / ((k : ℝ) + 1) := by
        by_cases hxK : x ∈ K
        · have hχxle := hχD x hxK
          have hpdχxle := hpdχD x hxK a
          have hQerr := (hP k x hxK).1
          have hPerr := (hP k x hxK).2 a
          have hterm1 :
              |pderiv (χ n) x a| * |qfun (P k) x - f x| ≤ D * δ k :=
            mul_le_mul hpdχxle hQerr (abs_nonneg _) (le_of_lt hDpos)
          have hterm2 :
              |χ n x| * |pderiv (qfun (P k)) x a - pderiv f x a| ≤ D * δ k :=
            mul_le_mul hχxle hPerr (abs_nonneg _) (le_of_lt hDpos)
          calc
            |pderiv (fun y : DataSpace d => F (m k) y - f y) x a|
                = |pderiv
                    (fun y : DataSpace d => χ n y * (qfun (P k) y - f y)) x a| := by
              rw [hdiff_eq]
            _ = |pderiv (χ n) x a * (qfun (P k) x - f x) +
                  χ n x * (pderiv (qfun (P k)) x a - pderiv f x a)| := by
              rw [hprod_deriv]
            _ ≤ |pderiv (χ n) x a * (qfun (P k) x - f x)| +
                  |χ n x * (pderiv (qfun (P k)) x a - pderiv f x a)| :=
              abs_add_le _ _
            _ = |pderiv (χ n) x a| * |qfun (P k) x - f x| +
                  |χ n x| * |pderiv (qfun (P k)) x a - pderiv f x a| := by
              simp [abs_mul]
            _ ≤ D * δ k + D * δ k := add_le_add hterm1 hterm2
            _ ≤ 1 / ((k : ℝ) + 1) := htwice_le
        · have hKclosed : IsClosed K := hK.isClosed
          have hev : (fun y : DataSpace d => F (m k) y - f y) =ᶠ[nhds x] 0 := by
            filter_upwards [hKclosed.isOpen_compl.mem_nhds hxK] with y hy
            have hχy0 : χ n y = 0 := hχ_zero y hy
            have hfy0 : f y = 0 := by
              by_contra hfy
              exact hy (hsupp_f_subset_K y hfy)
            simp [hFmk y, hχy0, hfy0]
          have hfderiv0 :
              fderiv ℝ (fun y : DataSpace d => F (m k) y - f y) x = 0 := by
            simpa [fderiv_const] using hev.fderiv_eq
          unfold pderiv
          rw [hfderiv0]
          simp
          exact hkden_pos.le
      exact ⟨hval_le, hderiv_le⟩
    refine ⟨m, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro k hk x a
    have hsmall : 1 / ((k : ℝ) + 1) ≤ ε := by
      have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      have hN' : 1 / ε < (k : ℝ) + 1 := by linarith
      have hlt : 1 < ε * ((k : ℝ) + 1) := by
        calc
          1 = ε * (1 / ε) := by field_simp [hε.ne']
          _ < ε * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hN' hε
      exact le_of_lt ((div_lt_iff₀ hpos).mpr hlt)
    exact ⟨le_trans (hglobal k x a).1 hsmall, le_trans (hglobal k x a).2 hsmall⟩
  /- @proof-region region.target-node.session.4f285f7aef613538 end -/

end Statlib.Imported

