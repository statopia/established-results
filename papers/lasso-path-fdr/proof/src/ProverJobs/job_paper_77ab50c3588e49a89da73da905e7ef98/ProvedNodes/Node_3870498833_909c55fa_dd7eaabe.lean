import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ProvedNodes.Node_1897714862_1129770d_6a007f2e
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_gaussian_kernel_control_909c55fa : ∀ (delta : ℝ) (hDelta : 0 < delta) (hDeltaNe : delta ≠ 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta)),
    let gamma : (m : ℕ) → Measure (LassoDesign (n m) (p m)) := fun m =>
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    ∃ (c1 : ℝ) (K : (m : ℕ) → Set (LassoDesign (n m) (p m))),
      0 < c1 ∧
      (∀ m : ℕ, MeasurableSet (K m)) ∧
      Tendsto (fun m : ℕ => (gamma m).real (K m)) atTop (𝓝 (1 : ℝ)) ∧
      (∀ (m : ℕ) (X : LassoDesign (n m) (p m)), X ∈ K m →
        ∀ v : LassoVec (p m), X.mulVec v = 0 →
          (lassoL2Norm v) ^ 2 ≤ c1 * (∑ j : Fin (p m), |v j|) ^ 2 / (p m : ℝ)) := by
  /- @proof-region region.target-node.session.87346ffef749a82a begin -/
  classical
  intro delta hDelta hDeltaNe n p hnPos hpPos hn hp hRatio gamma
  let nu : ℝ := min (delta / 2) (1 / 2)
  have hNuPos : 0 < nu := lt_min (by linarith) (by norm_num)
  have hNuLe : nu ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hNuDelta : nu < delta := (min_le_left _ _).trans_lt (by linarith)
  have hDims : ∀ᶠ m in atTop, (p m : ℝ) * nu < n m := by
    filter_upwards [hRatio.eventually_const_lt hNuDelta] with m hm
    have hpR : (0 : ℝ) < p m := by exact_mod_cast hpPos m
    simpa only [mul_comm nu] using (lt_div_iff₀ hpR).mp hm
  have hProjector : ∀ (m : ℕ), (p m : ℝ) * nu < n m →
      ∃ F : LassoDesign (n m) (p m) → Matrix (Fin (p m)) (Fin (p m)) ℝ,
        Measurable F ∧
        (∀ᵐ X ∂(gamma m), (F X).transpose = F X ∧ F X * F X = F X ∧
          Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (F X))) =
            ⌊(p m : ℝ) * (1 - nu)⌋₊) ∧
        (∀ Q : Matrix (Fin (p m)) (Fin (p m)) ℝ, Q.transpose * Q = 1 →
          Measure.map (fun P : Matrix (Fin (p m)) (Fin (p m)) ℝ =>
            Q * P * Q.transpose) (Measure.map F (gamma m)) = Measure.map F (gamma m)) ∧
        (∀ X v, X.mulVec v = 0 → (F X).mulVec v = v) := by
    intro m hm
    obtain ⟨F, hF, hRank, hInv, hFix⟩ := gaussian_design_kernel_projector_law_1129770d
      (n m) (p m) (hnPos m) (hpPos m) nu hNuPos hNuLe hm
    refine ⟨F, hF, ?_, hInv, hFix⟩
    filter_upwards [hRank] with X hX
    exact hX
  obtain ⟨c, hc, hKashin⟩ := ext_kashin_s_theorem_theorem_f_1_in_3_6515c10a nu hNuPos hNuLe
  have hLow : Tendsto (fun m : ℕ => 1 - (2 : ℝ)⁻¹ ^ p m) atTop (𝓝 1) := by
    have hPow : Tendsto (fun d : ℕ => (2 : ℝ)⁻¹ ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub (hPow.comp hp)
  have hProb (m : ℕ) : IsProbabilityMeasure (gamma m) := by
    have hPi : ∀ (d : ℕ) {A : Type} [MeasurableSpace A] (μ : Measure A)
        [IsProbabilityMeasure μ], IsProbabilityMeasure (Measure.pi (fun _ : Fin d => μ)) := by
      intro d A _ μ _
      constructor
      rw [Measure.pi_univ]
      simp
    dsimp only [gamma]
    letI := hPi (p m) (gaussianReal 0 ((n m : ℝ≥0)⁻¹))
    exact hPi (n m) _
  let G (d : ℕ) : Set (LassoDesign d d) :=
    ⋂ x : LassoVec d, {P | c * lassoL2Norm (P.mulVec x) ≤
      (∑ i : Fin d, |P.mulVec x i|) / Real.sqrt (d : ℝ)}
  have hG (d : ℕ) : MeasurableSet (G d) := by
    apply IsClosed.measurableSet
    apply isClosed_iInter
    intro x
    have hV : Continuous (fun P : LassoDesign d d => P.mulVec x) :=
      continuous_id.matrix_mulVec continuous_const
    apply isClosed_le
    · unfold lassoL2Norm
      fun_prop
    · fun_prop
  let b : ℝ := (c ^ 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hEvents (m : ℕ) (hm : (p m : ℝ) * nu < n m) :
      ∃ K : Set (LassoDesign (n m) (p m)), MeasurableSet K ∧
        1 - (2 : ℝ)⁻¹ ^ p m ≤ (gamma m).real K ∧
        ∀ X ∈ K, ∀ v : LassoVec (p m), X.mulVec v = 0 →
          lassoL2Norm v ^ 2 ≤ b * (∑ j : Fin (p m), |v j|) ^ 2 / (p m : ℝ) := by
    obtain ⟨F, hF, hRank, hInv, hFix⟩ := hProjector m hm
    let mu := Measure.map F (gamma m)
    letI := hProb m
    have hMu : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map hF.aemeasurable
    have hTrace (P : LassoDesign (p m) (p m)) (hP : P * P = P) :
        P.trace = (Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) : ℝ) := by
      let E := LassoVec (p m)
      let f : E →ₗ[ℝ] E := P.mulVecLin
      have hf : IsIdempotentElem f := by
        change f.comp f = f
        dsimp only [f]
        rw [← Matrix.mulVecLin_mul, hP]
      let e := Submodule.prodEquivOfIsCompl f.range f.ker (LinearMap.IsIdempotentElem.isCompl hf)
      let u := Module.finBasis ℝ f.range
      let v := Module.finBasis ℝ f.ker
      let a := (u.prod v).map e
      have hLeft (i : Fin (Module.finrank ℝ f.range)) : a (Sum.inl i) = (u i : E) := by
        rw [Module.Basis.map_apply, Module.Basis.prod_apply]
        change (u i : E) + (0 : E) = (u i : E)
        simp
      have hRight (i : Fin (Module.finrank ℝ f.ker)) : a (Sum.inr i) = (v i : E) := by
        rw [Module.Basis.map_apply, Module.Basis.prod_apply]
        change (0 : E) + (v i : E) = (v i : E)
        simp
      have hFixRange (x : f.range) : f (x : E) = (x : E) := by
        obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.property
        rw [← hy]
        exact congrArg (fun g : E →ₗ[ℝ] E => g y) hf
      have hLeftDiag (i : Fin (Module.finrank ℝ f.range)) :
          (LinearMap.toMatrix a a f) (Sum.inl i) (Sum.inl i) = 1 := by
        rw [LinearMap.toMatrix_apply, hLeft i, hFixRange, ← hLeft i, Module.Basis.repr_self]
        simp
      have hRightDiag (i : Fin (Module.finrank ℝ f.ker)) :
          (LinearMap.toMatrix a a f) (Sum.inr i) (Sum.inr i) = 0 := by
        rw [LinearMap.toMatrix_apply, hRight i, LinearMap.mem_ker.mp (v i).property]
        simp
      have hStandard : LinearMap.trace ℝ E f = P.trace := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (p m))) f]
        change (LinearMap.toMatrix' (Matrix.toLin' P)).trace = P.trace
        rw [LinearMap.toMatrix'_toLin']
      rw [← hStandard, LinearMap.trace_eq_matrix_trace ℝ a f]
      change (∑ i, (LinearMap.toMatrix a a f) i i) = (Module.finrank ℝ f.range : ℝ)
      simp [Fintype.sum_sum_type, hLeftDiag, hRightDiag]
    have hMuRank : ∀ᵐ P ∂mu, P.transpose = P ∧ P * P = P ∧
        Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) =
          ⌊(p m : ℝ) * (1 - nu)⌋₊ := by
      let k : ℕ := ⌊(p m : ℝ) * (1 - nu)⌋₊
      have hClosed : IsClosed {P : LassoDesign (p m) (p m) |
          P.transpose = P ∧ P * P = P ∧ P.trace = (k : ℝ)} := by
        have hT : Continuous (fun P : LassoDesign (p m) (p m) => P.trace) := by
          unfold Matrix.trace Matrix.diag
          fun_prop
        exact (isClosed_eq (by fun_prop) continuous_id).inter
          ((isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq hT continuous_const))
      have hMuTrace : ∀ᵐ P : LassoDesign (p m) (p m) ∂mu,
          P.transpose = P ∧ P * P = P ∧ P.trace = (k : ℝ) := by
        apply (ae_map_iff hF.aemeasurable hClosed.measurableSet).2
        filter_upwards [hRank] with X hX
        exact ⟨hX.1, hX.2.1, by rw [hTrace _ hX.2.1, hX.2.2]⟩
      filter_upwards [hMuTrace] with P hP
      refine ⟨hP.1, hP.2.1, ?_⟩
      have hEq := (hTrace P hP.2.1).symm.trans hP.2.2
      exact_mod_cast hEq
    have hK := hKashin (p m) (hpPos m) mu hMu hMuRank hInv
    have hSub : {P : LassoDesign (p m) (p m) | ∀ x : LassoVec (p m),
        P.mulVec x = x → c * lassoL2Norm x ≤
          (∑ i : Fin (p m), |x i|) / Real.sqrt (p m : ℝ)} ∩
        {P | P * P = P} ⊆ G (p m) := by
      intro P hP
      refine Set.mem_iInter.mpr fun x => hP.1 (P.mulVec x) ?_
      calc
        P.mulVec (P.mulVec x) = (P * P).mulVec x := Matrix.mulVec_mulVec x P P
        _ = P.mulVec x := by rw [show P * P = P from hP.2]
    have hGbound : 1 - (2 : ℝ)⁻¹ ^ p m ≤ mu.real (G (p m)) := by
      letI := hMu
      have hIdem : ∀ᵐ P ∂mu, P * P = P := hMuRank.mono fun _ h => h.2.1
      have hNull : mu {P | P * P = P}ᶜ = 0 := by
        exact hIdem
      refine hK.trans ?_
      have hLe := measureReal_mono (μ := mu) hSub
      simpa only [Measure.real_def, measure_inter_conull hNull] using hLe
    refine ⟨F ⁻¹' G (p m), hF (hG _), ?_, ?_⟩
    · simpa only [mu, Measure.real_def, Measure.map_apply hF (hG _)] using hGbound
    · intro X hX v hv
      have hV := Set.mem_iInter.mp (show F X ∈ G (p m) from hX) v
      change c * lassoL2Norm ((F X).mulVec v) ≤
        (∑ i : Fin (p m), |(F X).mulVec v i|) / Real.sqrt (p m : ℝ) at hV
      rw [hFix X v hv] at hV
      have hpR : (0 : ℝ) < p m := by exact_mod_cast hpPos m
      have hs : 0 < Real.sqrt (p m : ℝ) := by positivity
      have hVN : 0 ≤ lassoL2Norm v := by unfold lassoL2Norm; positivity
      have hsquare : (c * lassoL2Norm v) ^ 2 ≤
          ((∑ i : Fin (p m), |v i|) / Real.sqrt (p m : ℝ)) ^ 2 := by
        gcongr
      rw [mul_pow, div_pow, Real.sq_sqrt hpR.le] at hsquare
      have hc2 : 0 < c ^ 2 := by positivity
      calc
        lassoL2Norm v ^ 2 ≤ ((∑ i : Fin (p m), |v i|) ^ 2 / (p m : ℝ)) / c ^ 2 :=
          (le_div_iff₀ hc2).mpr (by simpa only [mul_comm] using hsquare)
        _ = b * (∑ i : Fin (p m), |v i|) ^ 2 / (p m : ℝ) := by
          dsimp only [b]
          field_simp
  let K (m : ℕ) : Set (LassoDesign (n m) (p m)) :=
    if hm : (p m : ℝ) * nu < n m then (hEvents m hm).choose else ∅
  refine ⟨b, K, hb, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : (p m : ℝ) * nu < n m
    · simpa only [K, dif_pos hm] using (hEvents m hm).choose_spec.1
    · simp [K, hm]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
    · filter_upwards [hDims] with m hm
      simpa only [K, dif_pos hm] using (hEvents m hm).choose_spec.2.1
    · exact Filter.Eventually.of_forall fun m => by
        letI := hProb m
        exact measureReal_le_one
  · intro m X hX v hv
    by_cases hm : (p m : ℝ) * nu < n m
    · exact (hEvents m hm).choose_spec.2.2 X (by simpa only [K, dif_pos hm] using hX) v hv
    · simp [K, hm] at hX
  /- @proof-region region.target-node.session.87346ffef749a82a end -/

end

end Statlib.Imported

