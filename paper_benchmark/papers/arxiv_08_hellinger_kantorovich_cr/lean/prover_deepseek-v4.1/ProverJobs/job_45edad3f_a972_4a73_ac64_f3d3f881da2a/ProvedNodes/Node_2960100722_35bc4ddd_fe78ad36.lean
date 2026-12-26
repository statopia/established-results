import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2536577908_4ba608ca_3601b885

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
theorem real_polynomial_c1_approx_compact_35bc4ddd : ∀ (d : ℕ)
    (f : DataSpace d → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (K : Set (DataSpace d)) (hK : IsCompact K)
    (eps : ℝ) (heps : 0 < eps),
    ∃ P : MvPolynomial (Fin d) ℝ,
      ∀ x ∈ K,
        |MvPolynomial.eval x P - f x| ≤ eps ∧
          ∀ a : Fin d,
            |pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a -
              pderiv f x a| ≤ eps := by
  /- @proof-region region.target-node.session.52e1ab55f5c3705a begin -/
  intro d f hf K hK eps heps
  by_cases hKempty : K = ∅
  · refine ⟨0, ?_⟩
    intro x hx
    exact absurd hx (by simp [hKempty])
  · have hbox : ∃ A B : Fin d → ℝ,
        (∀ i : Fin d, A i < B i) ∧
          ∀ x ∈ K, ∀ i : Fin d, A i ≤ x i ∧ x i ≤ B i := by
      obtain ⟨r, hr⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : DataSpace d)).mp hK.isBounded
      let C : ℝ := max r 0
      have hC0 : 0 ≤ C := le_max_right r 0
      refine ⟨fun _ => -(C + 1), fun _ => C + 1, ?_, ?_⟩
      · intro i
        change -(C + 1) < C + 1
        linarith
      · intro x hx i
        have hdist : dist x 0 ≤ r := Metric.mem_closedBall.mp (hr hx)
        have hnorm : ‖x‖ ≤ r := by simpa [dist_eq_norm] using hdist
        have hcoord : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        have hle : |x i| ≤ C + 1 := by
          have hrC : r ≤ C := le_max_left r 0
          linarith
        exact abs_le.mp hle
    obtain ⟨A, B, hAB, hKbox⟩ := hbox
    let s : Fin d → ℝ := fun i => B i - A i
    have hs : ∀ i : Fin d, 0 < s i := by
      intro i
      exact sub_pos.mpr (hAB i)
    let Φ : DataSpace d → DataSpace d := fun t i => A i + s i * t i
    let Ψ : DataSpace d → DataSpace d := fun x i => (x i - A i) / s i
    have hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := by
      rw [contDiff_pi]
      intro i
      change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : DataSpace d => A i + s i * t i)
      have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun t : DataSpace d => s i * t i) := by
        simpa using (ContinuousLinearMap.contDiff
          ((s i) • (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d => ℝ) i : DataSpace d →L[ℝ] ℝ)))
      exact contDiff_const.add hlin
    let g : DataSpace d → ℝ := f ∘ Φ
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      hf.comp hΦ
    let δ : ℝ := eps / (1 + ∑ i : Fin d, (s i)⁻¹)
    have hδ : 0 < δ := by
      unfold δ
      apply div_pos heps
      have hsum : 0 ≤ ∑ i : Fin d, (s i)⁻¹ := by
        refine Finset.sum_nonneg ?_
        intro i hi
        exact inv_nonneg.mpr (le_of_lt (hs i))
      linarith
    have hδle : δ ≤ eps := by
      unfold δ
      have hsum : 0 ≤ ∑ i : Fin d, (s i)⁻¹ := by
        refine Finset.sum_nonneg ?_
        intro i hi
        exact inv_nonneg.mpr (le_of_lt (hs i))
      have hD : 1 ≤ 1 + ∑ i : Fin d, (s i)⁻¹ := by linarith
      have hDpos : 0 < 1 + ∑ i : Fin d, (s i)⁻¹ := by linarith
      rw [div_le_iff₀ hDpos]
      nlinarith
    obtain ⟨P, hP⟩ :=
      multivariate_bernstein_c1_approx_unit_cube_4ba608ca d g hg δ hδ
    let subst : Fin d → MvPolynomial (Fin d) ℝ := fun i =>
      MvPolynomial.C (-(A i / s i)) + MvPolynomial.C ((s i)⁻¹) * MvPolynomial.X i
    let Q : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval subst P
    have hQeval (y : DataSpace d) :
        MvPolynomial.eval y Q = MvPolynomial.eval (Ψ y) P := by
      have hsub : (fun i : Fin d => MvPolynomial.aeval y (subst i)) = Ψ y := by
        funext i
        rw [MvPolynomial.aeval_eq_eval]
        simp [subst, Ψ]
        field_simp [ne_of_gt (hs i)]
        ring
      calc
        MvPolynomial.eval y Q
            = MvPolynomial.aeval y (MvPolynomial.bind₁ subst P) := by
              simp [Q, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_eq_eval]
        _ = MvPolynomial.aeval (fun i : Fin d => MvPolynomial.aeval y (subst i)) P :=
              MvPolynomial.aeval_bind₁ y subst P
        _ = MvPolynomial.aeval (Ψ y) P := by rw [hsub]
        _ = MvPolynomial.eval (Ψ y) P := by rw [MvPolynomial.aeval_eq_eval]
    have hpoly_diff : ∀ (p : MvPolynomial (Fin d) ℝ),
        Differentiable ℝ (fun t : DataSpace d => MvPolynomial.eval t p) := by
      intro p
      refine MvPolynomial.induction_on
        (motive := fun p => Differentiable ℝ (fun t : DataSpace d => MvPolynomial.eval t p))
        p ?_ ?_ ?_
      · intro c
        simpa using (differentiable_const (𝕜 := ℝ) (E := DataSpace d) (F := ℝ) c)
      · intro p q hp hq
        simpa [map_add] using hp.add hq
      · intro p n hp
        have hproj : Differentiable ℝ (fun t : DataSpace d => t n) :=
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d => ℝ) n : DataSpace d →L[ℝ] ℝ).differentiable
        simpa [map_mul] using hp.mul hproj
    have hΦΨ_all (y : DataSpace d) : Φ (Ψ y) = y := by
      funext i
      simp [Φ, Ψ]
      field_simp [ne_of_gt (hs i)]
      ring
    refine ⟨Q, ?_⟩
    intro x hx
    have hΨcube : ∀ i : Fin d, Ψ x i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hb := hKbox x hx i
      have hnum0 : 0 ≤ x i - A i := sub_nonneg.mpr hb.1
      have hle : x i - A i ≤ s i := by
        dsimp [s]
        linarith [hb.2]
      constructor
      · exact div_nonneg hnum0 (le_of_lt (hs i))
      · exact (div_le_one (hs i)).mpr hle
    have hPx := hP (Ψ x) hΨcube
    have hvalQ : MvPolynomial.eval x Q = MvPolynomial.eval (Ψ x) P :=
      hQeval x
    have hvalf : f x = g (Ψ x) := by
      simp [g, hΦΨ_all x]
    constructor
    · calc
        |MvPolynomial.eval x Q - f x|
            = |MvPolynomial.eval (Ψ x) P - g (Ψ x)| := by
              rw [hvalQ, hvalf]
        _ ≤ δ := hPx.1
        _ ≤ eps := hδle
    · intro a
      let LΨ : DataSpace d →L[ℝ] DataSpace d :=
        ContinuousLinearMap.pi (fun i : Fin d =>
          (s i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d => ℝ) i))
      have hcoord : ∀ i : Fin d,
          HasFDerivAt (fun z : DataSpace d => (z i - A i) / s i)
            ((s i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d => ℝ) i)) x := by
        intro i
        have hlin : HasFDerivAt (fun z : DataSpace d => (s i)⁻¹ * z i)
            ((s i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d => ℝ) i)) x :=
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d => ℝ) i : DataSpace d →L[ℝ] ℝ).hasFDerivAt).const_mul ((s i)⁻¹)
        have hsum : HasFDerivAt
            (fun z : DataSpace d => (-(A i / s i)) + (s i)⁻¹ * z i)
            ((s i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d => ℝ) i)) x := by
          have hsum0 := (hasFDerivAt_const (𝕜 := ℝ) (F := ℝ) (-(A i / s i)) x).add hlin
          simpa only [Pi.add_apply, zero_add] using hsum0
        have hfun : (fun z : DataSpace d => (z i - A i) / s i) =
            (fun z : DataSpace d => (-(A i / s i)) + (s i)⁻¹ * z i) := by
          funext z
          field_simp [ne_of_gt (hs i)]
          ring
        rw [hfun]
        exact hsum
      have hΨderiv : HasFDerivAt Ψ LΨ x := by
        change HasFDerivAt
          (fun z : DataSpace d => fun i : Fin d => (z i - A i) / s i)
          (ContinuousLinearMap.pi fun i : Fin d =>
            (s i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d => ℝ) i)) x
        rw [hasFDerivAt_pi]
        exact hcoord
      have hΨdiff : DifferentiableAt ℝ Ψ x := hΨderiv.differentiableAt
      have hLsingle : LΨ (Pi.single a (1 : ℝ)) = Pi.single a ((s a)⁻¹) := by
        ext i
        by_cases hia : i = a
        · subst hia
          simp [LΨ]
        · simp [LΨ, hia]
      have hfderivΨ : fderiv ℝ Ψ x = LΨ := hΨderiv.fderiv
      have hchain (F : DataSpace d → ℝ) (hF : DifferentiableAt ℝ F (Ψ x)) :
          pderiv (F ∘ Ψ) x a = (s a)⁻¹ * pderiv F (Ψ x) a := by
        rw [pderiv, fderiv_comp x hF hΨdiff, hfderivΨ]
        change (fderiv ℝ F (Ψ x)) (LΨ (Pi.single a (1 : ℝ))) =
          (s a)⁻¹ * pderiv F (Ψ x) a
        rw [hLsingle, pderiv]
        have hsingle : (Pi.single a ((s a)⁻¹) : DataSpace d) =
            (s a)⁻¹ • (Pi.single a (1 : ℝ) : DataSpace d) := by
          ext i
          by_cases hia : i = a
          · subst hia
            simp
          · simp [hia]
        rw [hsingle, (fderiv ℝ F (Ψ x)).map_smul]
        simp
      let Fp : DataSpace d → ℝ := fun t => MvPolynomial.eval t P
      have hDFQ : pderiv (fun y : DataSpace d => MvPolynomial.eval y Q) x a =
          (s a)⁻¹ * pderiv (fun t : DataSpace d => MvPolynomial.eval t P) (Ψ x) a := by
        have hcomp : (fun y : DataSpace d => MvPolynomial.eval y Q) = Fp ∘ Ψ := by
          funext y
          exact hQeval y
        rw [hcomp]
        exact hchain Fp (hpoly_diff P).differentiableAt
      have hGdiff : DifferentiableAt ℝ g (Ψ x) :=
        (hg.differentiable (by simp)).differentiableAt
      have hfg : f = g ∘ Ψ := by
        funext y
        simp [g, hΦΨ_all y]
      have hFf : pderiv f x a = (s a)⁻¹ * pderiv g (Ψ x) a := by
        rw [hfg]
        exact hchain g hGdiff
      have hterm : (s a)⁻¹ * δ ≤ eps := by
        unfold δ
        have hsum : 0 ≤ ∑ j : Fin d, (s j)⁻¹ :=
          Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (le_of_lt (hs j)))
        have hDpos : 0 < 1 + ∑ j : Fin d, (s j)⁻¹ := by linarith
        have hi_sum : (s a)⁻¹ ≤ ∑ j : Fin d, (s j)⁻¹ :=
          Finset.single_le_sum (fun j _ => inv_nonneg.mpr (le_of_lt (hs j)))
            (Finset.mem_univ a)
        have hi_D : (s a)⁻¹ ≤ 1 + ∑ j : Fin d, (s j)⁻¹ := by linarith
        calc
          (s a)⁻¹ * (eps / (1 + ∑ j : Fin d, (s j)⁻¹))
              ≤ (1 + ∑ j : Fin d, (s j)⁻¹) *
                  (eps / (1 + ∑ j : Fin d, (s j)⁻¹)) := by
                exact mul_le_mul_of_nonneg_right hi_D (le_of_lt (div_pos heps hDpos))
          _ = eps := by field_simp [ne_of_gt hDpos]
      calc
        |pderiv (fun y : DataSpace d => MvPolynomial.eval y Q) x a - pderiv f x a|
            = |(s a)⁻¹ *
                (pderiv (fun t : DataSpace d => MvPolynomial.eval t P) (Ψ x) a -
                  pderiv g (Ψ x) a)| := by
              rw [hDFQ, hFf, ← mul_sub]
        _ = |(s a)⁻¹| *
              |pderiv (fun t : DataSpace d => MvPolynomial.eval t P) (Ψ x) a -
                pderiv g (Ψ x) a| := by rw [abs_mul]
        _ = (s a)⁻¹ *
              |pderiv (fun t : DataSpace d => MvPolynomial.eval t P) (Ψ x) a -
                pderiv g (Ψ x) a| := by
              rw [abs_of_pos (inv_pos.mpr (hs a))]
        _ ≤ (s a)⁻¹ * δ := by
              exact mul_le_mul_of_nonneg_left (hPx.2 a)
                (le_of_lt (inv_pos.mpr (hs a)))
        _ ≤ eps := hterm
  /- @proof-region region.target-node.session.52e1ab55f5c3705a end -/

end Statlib.Imported

