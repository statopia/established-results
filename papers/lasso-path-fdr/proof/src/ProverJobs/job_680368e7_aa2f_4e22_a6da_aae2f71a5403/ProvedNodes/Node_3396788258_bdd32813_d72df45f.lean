import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2812163370_a203f978_10297a5e

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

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
theorem lasso_response_energy_limit_bdd32813 : ∀ (delta : ℝ) (hDelta : 0 < delta) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hProb : IsProbabilityMeasure prior)
    (hSquare : Integrable (fun b : ℝ => b ^ 2) prior) (s : ℝ≥0),
    ∀ t : ℝ, 0 < t →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior s).real
        {sample : LassoSample (n m) (p m) |
          t < |(∑ i : Fin (n m), (lassoResponse sample i) ^ 2) / (p m : ℝ) -
            ((∫ b : ℝ, b ^ 2 ∂prior) + delta * (s : ℝ) ^ 2)|})
        atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.c7bc06e5aa267034 begin -/
  classical
  intro delta hDelta n p hnPos hpPos hn hp hRatio prior hProb hSquare s t ht
  letI : IsProbabilityMeasure prior := hProb
  let μ : ℝ := ∫ b : ℝ, b ^ 2 ∂prior
  let a : ℝ := μ + delta * (s : ℝ) ^ 2
  let P (k : ℕ) : Measure (LassoVec k) := Measure.pi (fun _ : Fin k => prior)
  let G (k : ℕ) : Measure (LassoVec k) := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
  let avg (k : ℕ) (x : LassoVec k) : ℝ := (∑ i : Fin k, (x i) ^ 2) / (k : ℝ)
  let A (m : ℕ) (b : LassoVec (p m)) : ℝ := avg (p m) b +
    ((n m : ℝ) / (p m : ℝ)) * (s : ℝ) ^ 2
  have havg (k : ℕ) : Measurable (avg k) := by
    dsimp [avg]
    fun_prop
  have hA (m : ℕ) : Measurable (A m) := by
    dsimp [A]
    fun_prop
  have hTransport (m : ℕ) : (lassoWorkingLaw (n m) (p m) prior s).real
      {sample : LassoSample (n m) (p m) |
        t < |(∑ i : Fin (n m), (lassoResponse sample i) ^ 2) / (p m : ℝ) - a|} =
      ((P (p m)).prod (G (n m))).real
        {bw : LassoVec (p m) × LassoVec (n m) | t < |A m bw.1 * avg (n m) bw.2 - a|} := by
    exact lasso_response_energy_gaussian_product_transport_a203f978
      (n m) (p m) (hnPos m) (hpPos m) prior hProb s a t
  change Tendsto (fun m => (lassoWorkingLaw (n m) (p m) prior s).real
    {sample : LassoSample (n m) (p m) |
      t < |(∑ i : Fin (n m), (lassoResponse sample i) ^ 2) / (p m : ℝ) - a|}) atTop (𝓝 0)
  simp_rw [hTransport]
  let seqLaw (Q : Measure ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => Q)
  let seqAvg (k : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ Finset.range k, (x i) ^ 2) / (k : ℝ)
  have hseqAvg (k : ℕ) : Measurable (seqAvg k) := by
    dsimp [seqAvg]
    fun_prop
  have hStrong (Q : Measure ℝ) [IsProbabilityMeasure Q]
      (hQ : Integrable (fun x : ℝ => x ^ 2) Q) :
      ∀ᵐ x ∂seqLaw Q, Tendsto (fun k => seqAvg k x) atTop (𝓝 (∫ z : ℝ, z ^ 2 ∂Q)) := by
    let X (i : ℕ) (x : ℕ → ℝ) : ℝ := (x i) ^ 2
    have hqi : Measurable (fun z : ℝ => z ^ 2) := by fun_prop
    have hEval (i : ℕ) : MeasurePreserving (Function.eval i) (seqLaw Q) Q :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
    have hInd : iIndepFun X (seqLaw Q) :=
      iIndepFun_infinitePi (X := fun _ : ℕ => fun z : ℝ => z ^ 2) (fun _ => hqi)
    have hInt : Integrable (X 0) (seqLaw Q) :=
      ((hEval 0).integrable_comp hQ.aestronglyMeasurable).mpr hQ
    have hDist (i : ℕ) : IdentDistrib (X i) (fun z : ℝ => z ^ 2) (seqLaw Q) Q := by
      refine ⟨(hqi.comp (hEval i).1).aemeasurable, hqi.aemeasurable, ?_⟩
      change Measure.map ((fun z : ℝ => z ^ 2) ∘ Function.eval i) (seqLaw Q) = _
      rw [← Measure.map_map hqi (hEval i).1, (hEval i).2]
    have hLaw := strong_law_ae_real X hInt (fun _ _ hij => hInd.indepFun hij)
      (fun i => (hDist i).trans (hDist 0).symm)
    rw [(hDist 0).integral_eq] at hLaw
    exact hLaw
  have hGaussInt : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hGaussMean : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (show AEMeasurable id (gaussianReal 0 1) by fun_prop)] at hv
    simpa [id, integral_id_gaussianReal] using hv
  let trunc (k : ℕ) (x : ℕ → ℝ) : LassoVec k := fun i => x i.val
  have htrunc (k : ℕ) : Measurable (trunc k) := by
    dsimp [trunc]
    fun_prop
  have htruncAvg (k : ℕ) (x : ℕ → ℝ) : avg k (trunc k x) = seqAvg k x := by
    dsimp [avg, trunc, seqAvg]
    rw [Fin.sum_univ_eq_sum_range (fun i => (x i) ^ 2)]
  have htruncLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] (k : ℕ) :
      MeasurePreserving (trunc k) (seqLaw Q) (Measure.pi (fun _ : Fin k => Q)) := by
    let I := Finset.range k
    let e : Fin k ≃ (↥I) :=
      { toFun := fun i => ⟨i.val, by simp [I]⟩
        invFun := fun i => ⟨i.val, by
          have hi : i.val ∈ Finset.range k := i.property
          simpa only [Finset.mem_range] using hi⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun i => by ext; rfl }
    have hR : MeasurePreserving I.restrict (seqLaw Q) (Measure.pi (fun _ : ↥I => Q)) :=
      ⟨I.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ => Q)⟩
    have hE := measurePreserving_piCongrLeft (α := fun _ : Fin k => ℝ) (fun _ : Fin k => Q) e.symm
    have hEq : (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e.symm :
        (↥I → ℝ) → (Fin k → ℝ)) ∘ I.restrict = trunc k := by
      funext x i
      have he := MeasurableEquiv.piCongrLeft_apply_apply e.symm
        (β := fun _ : Fin k => ℝ) (I.restrict x) (e i)
      rw [e.symm_apply_apply] at he
      exact he
    rw [← hEq]
    exact hE.comp hR
  let γ := gaussianReal 0 1
  let M := (seqLaw prior).prod (seqLaw γ)
  let J (m : ℕ) : ((ℕ → ℝ) × (ℕ → ℝ)) → LassoVec (p m) × LassoVec (n m) :=
    Prod.map (trunc (p m)) (trunc (n m))
  have hJ (m : ℕ) : MeasurePreserving (J m) M ((P (p m)).prod (G (n m))) := by
    have h1 := htruncLaw prior (p m)
    have h2 := htruncLaw γ (n m)
    refine ⟨by dsimp [J, Prod.map]; fun_prop, ?_⟩
    change Measure.map (Prod.map (trunc (p m)) (trunc (n m)))
      ((seqLaw prior).prod (seqLaw γ)) = _
    rw [← Measure.map_prod_map _ _ h1.1 h2.1, h1.2, h2.2]
  let F (m : ℕ) (x : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
    (seqAvg (p m) x.1 + ((n m : ℝ) / (p m : ℝ)) * (s : ℝ) ^ 2) * seqAvg (n m) x.2
  have hF (m : ℕ) : Measurable (F m) := by
    dsimp [F]
    fun_prop
  have hFirst : ∀ᵐ x ∂M, Tendsto (fun k => seqAvg k x.1) atTop (𝓝 μ) :=
    Measure.quasiMeasurePreserving_fst.ae (hStrong prior hSquare)
  have hSecond : ∀ᵐ x ∂M, Tendsto (fun k => seqAvg k x.2) atTop (𝓝 (1 : ℝ)) := by
    have h := hStrong γ hGaussInt
    change (∀ᵐ x ∂seqLaw γ, Tendsto (fun k => seqAvg k x) atTop
      (𝓝 (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1))) at h
    rw [hGaussMean] at h
    exact Measure.quasiMeasurePreserving_snd.ae h
  have hLim : ∀ᵐ x ∂M, Tendsto (fun m => F m x) atTop (𝓝 a) := by
    filter_upwards [hFirst, hSecond] with x hx hy
    have h1 := (hx.comp hp).add (hRatio.mul_const ((s : ℝ) ^ 2))
    simpa [F, a, Function.comp_def] using h1.mul (hy.comp hn)
  have hIn : TendstoInMeasure M F atTop (fun _ => a) :=
    tendstoInMeasure_of_tendsto_ae (fun m => (hF m).aestronglyMeasurable) hLim
  have hTail := (tendstoInMeasure_iff_measureReal_norm.mp hIn) t ht
  simp only [Real.norm_eq_abs] at hTail
  refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) hTail
  let E : Set (LassoVec (p m) × LassoVec (n m)) :=
    {bw | t < |A m bw.1 * avg (n m) bw.2 - a|}
  have hE : MeasurableSet E := by
    apply measurableSet_lt measurable_const
    fun_prop
  change ((P (p m)).prod (G (n m))).real E ≤ _
  rw [← (hJ m).measureReal_preimage hE.nullMeasurableSet]
  refine measureReal_mono (fun x hx => ?_) (measure_ne_top M _)
  
  change t < |A m (trunc (p m) x.1) * avg (n m) (trunc (n m) x.2) - a| at hx
  dsimp [A] at hx
  rw [htruncAvg, htruncAvg] at hx
  exact hx.le
  /- @proof-region region.target-node.session.c7bc06e5aa267034 end -/

end

end Statlib.Imported

