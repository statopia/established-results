import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3498148756_a253d926_da16fc3a

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem logistic_gaussian_joint_regularity_92c58953 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (R : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (ell : ℝ) (hell : 0 < ell),
    let gaussian : Measure (Fin r → ℝ) :=
      Measure.pi (fun _ : Fin r => gaussianReal 0 1)
    let F : (Fin m → ℝ) → ℝ :=
      fun x => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let U : ℝ × (Fin m → ℝ) → ℝ :=
      fun z => -(∫ g : Fin r → ℝ, F (z.2 + Real.sqrt z.1 • R g) ∂gaussian)
    let p : ℝ × (Fin m → ℝ) → (Fin m → ℝ) :=
      fun z j => fderiv ℝ (fun x : Fin m → ℝ => U (z.1, x)) z.2
        (fun k : Fin m => if k = j then 1 else 0)
    let q : ℝ × (Fin m → ℝ) → ℝ := fun z => ∑ j : Fin m, p z j
    let nonnegTime := (Set.Ici (0 : ℝ)).prod (Set.univ : Set (Fin m → ℝ))
    let posTime := (Set.Ioi (0 : ℝ)).prod (Set.univ : Set (Fin m → ℝ))
    (∀ (t : ℝ), 0 ≤ t → Differentiable ℝ (fun x : Fin m → ℝ => U (t, x))) ∧
      ContinuousOn U nonnegTime ∧ ContinuousOn p nonnegTime ∧
      ContDiffOn ℝ 3 U posTime ∧ ContDiffOn ℝ 2 p posTime ∧
      ContinuousOn
        (fun z : ℝ × (Fin m → ℝ) =>
          iteratedFDeriv ℝ 2 (fun x : Fin m → ℝ => U (z.1, x)) z.2) posTime ∧
      ContinuousOn
        (fun z : ℝ × (Fin m → ℝ) =>
          iteratedFDeriv ℝ 2 (fun x : Fin m → ℝ => q (z.1, x)) z.2) posTime := by
  /- @proof-region region.target-node.session.ea8e5b21e5aa4542 begin -/
  intro m r hm hr R ell hell gaussian F U p q nonnegTime posTime
  let E := Fin m → ℝ
  let A := ℝ × E
  let W : A → ℝ := fun z => -(∫ g : Fin r → ℝ, F (z.2 + z.1 • R g) ∂gaussian)
  obtain ⟨hF, hFb⟩ := logistic_bounded_iterated_derivatives_a253d926 m ell hell
  have hW : ContDiff ℝ 3 W := by
    let G := Fin r → ℝ
    let RR : G →L[ℝ] E := R.toContinuousLinearMap
    let fstA := ContinuousLinearMap.fst ℝ ℝ E
    let sndA := ContinuousLinearMap.snd ℝ ℝ E
    let T : G → A →L[ℝ] E := fun g => sndA + fstA.smulRight (RR g)
    have hT : Continuous T := continuous_const.add
      (((ContinuousLinearMap.smulRightL ℝ A E) fstA).continuous.comp RR.continuous)
    have hTnorm (g : G) : ‖T g‖ ≤ ‖sndA‖ + (‖fstA‖ * ‖RR‖) * ‖g‖ := by
      calc
        ‖T g‖ ≤ ‖sndA‖ + ‖fstA.smulRight (RR g)‖ := norm_add_le _ _
        _ = ‖sndA‖ + ‖fstA‖ * ‖RR g‖ := by rw [ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ ‖sndA‖ + (‖fstA‖ * ‖RR‖) * ‖g‖ := by
          rw [mul_assoc]
          gcongr
          exact RR.le_opNorm g
    let B : G → ℝ := fun g => ‖sndA‖ + (‖fstA‖ * ‖RR‖) * ‖g‖
    have hB (g : G) : 0 ≤ B g := by dsimp [B]; positivity
    haveI : IsProbabilityMeasure gaussian := by
      dsimp [gaussian]; infer_instance
    have hBi (k : ℕ) : Integrable (fun g : G => B g ^ k) gaussian := by
      by_cases hk : k = 0
      · subst k
        simpa using (integrable_const (μ := gaussian) (1 : ℝ))
      have hG : MemLp (fun g : G => g) (k : ENNReal) gaussian := by
        apply memLp_pi_iff.mpr
        intro i
        exact (memLp_id_gaussianReal (μ := 0) (v := 1) (k : NNReal)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i)
      have hLp : MemLp B (k : ENNReal) gaussian :=
        (memLp_const ‖sndA‖).add (hG.norm.const_mul (‖fstA‖ * ‖RR‖))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hB _)] using hLp.integrable_norm_pow hk
    let f : G → A → ℝ := fun g => F ∘ T g
    have hf (g : G) : ContDiff ℝ 3 (f g) := hF.comp (T g).contDiff
    have hb (k : ℕ) (hk : k ≤ 3) : ∃ C : ℝ, 0 ≤ C ∧
        ∀ z g, ‖iteratedFDeriv ℝ k (f g) z‖ ≤ C * B g ^ k := by
      obtain ⟨C, hC, hbC⟩ := hFb k hk
      refine ⟨C, hC, fun z g => ?_⟩
      have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      rw [(T g).iteratedFDeriv_comp_right hF z hk']
      calc
        _ ≤ ‖iteratedFDeriv ℝ k F (T g z)‖ * ∏ _ : Fin k, ‖T g‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ C * B g ^ k := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          gcongr
          · exact hbC _
          · exact hTnorm g
    let d (k : ℕ) (z : A) (g : G) := iteratedFDeriv ℝ k (f g) z
    have hdg (k : ℕ) (hk : k ≤ 3) (z : A) : Continuous (d k z) := by
      have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        ℝ (fun _ : Fin k => A) (fun _ : Fin k => E) ℝ
      have hM : Continuous (fun g : G => M (fun _ : Fin k => T g)) :=
        M.cont.comp (continuous_pi fun _ => hT)
      have hFz : Continuous (fun g : G => iteratedFDeriv ℝ k F (T g z)) :=
        (hF.continuous_iteratedFDeriv hk').comp (hT.clm_apply continuous_const)
      have hc := hM.clm_apply hFz
      convert hc using 1
      funext g
      exact (T g).iteratedFDeriv_comp_right hF z hk'
    let M (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => A) ℝ
    haveI (k : ℕ) : SecondCountableTopologyEither G (M k) :=
      secondCountableTopologyEither_of_left G (M k)
    let D (k : ℕ) (z : A) := ∫ g : G, d k z g ∂gaussian
    have hDi (k : ℕ) (hk : k ≤ 3) (z : A) : Integrable (d k z) gaussian := by
      obtain ⟨C, _, hC⟩ := hb k hk
      exact ((hBi k).const_mul C).mono' (hdg k hk z).aestronglyMeasurable
        (Filter.Eventually.of_forall (hC z))
    have hDc (k : ℕ) (hk : k ≤ 3) : Continuous (D k) := by
      have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      obtain ⟨C, _, hC⟩ := hb k hk
      exact continuous_of_dominated (fun z => (hdg k hk z).aestronglyMeasurable)
        (fun z => Filter.Eventually.of_forall (hC z)) ((hBi k).const_mul C)
        (Filter.Eventually.of_forall fun g => (hf g).continuous_iteratedFDeriv hk')
    let K (k : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => A) ℝ
    have hDer (k : ℕ) (hk : k < 3) (z : A) :
        HasFDerivAt (D k) (K k (D (k+1) z)) z := by
      have hk0 : k ≤ 3 := by omega
      have hk1 : k + 1 ≤ 3 := by omega
      have hk' : (k : WithTop ℕ∞) < 3 := by exact_mod_cast hk
      let L : M (k+1) →L[ℝ] (A →L[ℝ] M k) := (K k).toContinuousLinearEquiv.toContinuousLinearMap
      obtain ⟨C, _, hC⟩ := hb (k+1) hk1
      have hDg : HasFDerivAt (D k) (∫ g : G, L (d (k+1) z g) ∂gaussian) z := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := gaussian) (F := d k) (x₀ := z)
          (F' := fun x g => L (d (k+1) x g))
          (s := Set.univ) (bound := fun g : G => C * B g ^ (k+1))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact Filter.univ_mem
        · exact Filter.Eventually.of_forall fun x => (hdg k hk0 x).aestronglyMeasurable
        · exact hDi k hk0 z
        · exact L.continuous.comp_aestronglyMeasurable (hDi (k+1) hk1 z).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun g x _ =>
            ((K k).norm_map (d (k+1) x g)).le.trans (hC x g)
        · exact (hBi (k+1)).const_mul C
        · refine Filter.Eventually.of_forall fun g x _ => ?_
          have hh := ((ContDiff.differentiable_iteratedFDeriv hk' (hf g)) x).hasFDerivAt
          rw [fderiv_iteratedFDeriv] at hh
          exact hh
      have hcomm : (∫ g : G, L (d (k+1) z g) ∂gaussian) = K k (D (k+1) z) :=
        (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := M (k+1))
          (Fₗ := A →L[ℝ] M k) (φ := d (k+1) z) L (hDi (k+1) hk1 z))
      exact hcomm ▸ hDg
    let V : A → ℝ := fun z => ∫ g : G, f g z ∂gaussian
    have hVD : ∀ k : ℕ, k ≤ 3 → iteratedFDeriv ℝ k V = D k := by
      intro k
      induction k with
      | zero =>
        intro _
        funext z
        let I := continuousMultilinearCurryFin0 ℝ A ℝ
        let L : M 0 →L[ℝ] ℝ := I.toContinuousLinearEquiv.toContinuousLinearMap
        apply I.injective
        change L (iteratedFDeriv ℝ 0 V z) = L (D 0 z)
        have hc : (∫ g : G, L (d 0 z g) ∂gaussian) = L (D 0 z) :=
          ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := M 0) (Fₗ := ℝ)
            (φ := d 0 z) L (hDi 0 (by decide) z)
        rw [← hc]
        change I (iteratedFDeriv ℝ 0 V z) = ∫ g : G, I (d 0 z g) ∂gaussian
        simp only [I, d, continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
        rfl
      | succ k ih =>
        intro hk
        have hk' : k < 3 := by omega
        funext z
        apply (K k).injective
        have h := (hDer k hk' z).fderiv
        rw [← ih (by omega), fderiv_iteratedFDeriv] at h
        exact h
    have hV : ContDiff ℝ 3 V := by
      refine (contDiff_iff_continuous_differentiable (n := (3 : ℕ∞))).mpr ⟨?_, ?_⟩
      · intro k hk
        have hk' : k ≤ 3 := by exact_mod_cast hk
        rw [hVD k hk']
        exact hDc k hk'
      · intro k hk
        have hk' : k < 3 := by exact_mod_cast hk
        rw [hVD k (by omega)]
        exact fun z => (hDer k hk' z).differentiableAt
    exact hV.neg
  let S : A → A := fun z => (Real.sqrt z.1, z.2)
  have hS : Continuous S := (Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd
  have hSpos (n : WithTop ℕ∞) : ContDiffOn ℝ n S posTime := by
    have h1 : ContDiffOn ℝ n (fun z : A => z.1) posTime :=
      (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffOn
    have h2 : ContDiffOn ℝ n (fun z : A => z.2) posTime :=
      (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffOn
    exact (h1.sqrt (fun z hz => ne_of_gt hz.1)).prodMk h2
  have hU : U = W ∘ S := rfl
  have hUc : Continuous U := hU ▸ hW.continuous.comp hS
  have hU3 : ContDiffOn ℝ 3 U posTime := by
    rw [hU]
    exact hW.contDiffOn.comp (hSpos 3) (fun _ _ => Set.mem_univ _)
  let J : E →L[ℝ] A := ContinuousLinearMap.inr ℝ ℝ E
  let e : Fin m → E := fun j k => if k = j then 1 else 0
  let P : A → E := fun z j => fderiv ℝ W z (J (e j))
  have hslice (t : ℝ) (x : E) :
      HasFDerivAt (fun y : E => U (t, y)) ((fderiv ℝ W (S (t, x))).comp J) x := by
    have h := ((hW.differentiable (by norm_num)) (S (t, x))).hasFDerivAt
    have hJ : HasFDerivAt (fun y : E => (Real.sqrt t, y)) J x := by
      have heq : (fun y : E => (Real.sqrt t, (0 : E)) + J y) =
          (fun y : E => (Real.sqrt t, y)) := by
        funext y
        change (Real.sqrt t + 0, (0 : E) + y) = (Real.sqrt t, y)
        rw [add_zero, zero_add]
      rw [← heq]
      exact (J.hasFDerivAt (x := x)).const_add (Real.sqrt t, (0 : E))
    exact h.comp x hJ
  have hp : p = P ∘ S := by
    funext z j
    exact congrArg (fun D : E →L[ℝ] ℝ => D (e j)) (hslice z.1 z.2).fderiv
  have hP : ContDiff ℝ 2 P := by
    apply contDiff_pi.mpr
    intro j
    exact (ContinuousLinearMap.apply ℝ ℝ (J (e j))).contDiff.comp
      (hW.fderiv_right (by norm_num))
  have hpc : Continuous p := hp ▸ hP.continuous.comp hS
  have hp2 : ContDiffOn ℝ 2 p posTime := by
    rw [hp]
    exact hP.contDiffOn.comp (hSpos 2) (fun _ _ => Set.mem_univ _)
  have hess (V : A → ℝ) (hV : ContDiff ℝ 2 V) :
      Continuous (fun z : A => iteratedFDeriv ℝ 2 (fun x : E => V (Real.sqrt z.1, x)) z.2) := by
    let L := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
      (G := ℝ) (fun _ : Fin 2 => J)
    have hC : Continuous (fun z : A => L (iteratedFDeriv ℝ 2 V (S z))) :=
      L.continuous.comp ((hV.continuous_iteratedFDeriv (m := 2) (by norm_num)).comp hS)
    convert hC using 1
    funext z
    let a : A := (Real.sqrt z.1, 0)
    have hEq : (fun x : E => V (Real.sqrt z.1, x)) =
        (fun v : A => V (a + v)) ∘ J := by
      funext x
      change V (Real.sqrt z.1, x) = V (Real.sqrt z.1 + 0, (0 : E) + x)
      rw [add_zero, zero_add]
    have hVa : ContDiff ℝ 2 (fun v : A => V (a + v)) :=
      hV.comp (contDiff_const.add contDiff_id)
    rw [hEq, J.iteratedFDeriv_comp_right hVa z.2 (by norm_num), iteratedFDeriv_comp_add_left]
    have ha : a + J z.2 = S z := by
      change (Real.sqrt z.1 + 0, (0 : E) + z.2) = (Real.sqrt z.1, z.2)
      rw [add_zero, zero_add]
    rw [ha]
    rfl
  let Q : A → ℝ := fun z => ∑ j : Fin m, P z j
  have hQ : ContDiff ℝ 2 Q := ContDiff.sum (fun j _ => contDiff_pi.mp hP j)
  have hq : q = Q ∘ S := by
    funext z
    change (∑ j : Fin m, p z j) = Q (S z)
    rw [hp]
    rfl
  refine ⟨fun t _ x => (hslice t x).differentiableAt, hUc.continuousOn,
    hpc.continuousOn, hU3, hp2, ?_, ?_⟩
  · rw [hU]
    exact (hess W (hW.of_le (by norm_num))).continuousOn
  · rw [hq]
    exact (hess Q hQ).continuousOn
  /- @proof-region region.target-node.session.ea8e5b21e5aa4542 end -/

end Statlib.Imported

