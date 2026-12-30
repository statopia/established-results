import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem scalar_triangular_iid_clt_895df0cf : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega) (F : ProbabilityMeasure ℝ)
    (hMean : (∫ x : ℝ, x ∂(F : Measure ℝ)) = 0)
    (hSecond : (∫ x : ℝ, x ^ (2 : ℕ) ∂(F : Measure ℝ)) = 1)
    (hThird : Integrable (fun x : ℝ => |x| ^ (3 : ℕ)) (F : Measure ℝ))
    (q s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (d : ℝ) (hd : 0 < d)
    (hRatio : Tendsto (fun n : ℕ => (q n : ℝ) / (s n : ℝ)) atTop (𝓝 d))
    (Y : (n : ℕ) → Fin (q n) → Omega → ℝ)
    (hMeas : ∀ (n : ℕ) (j : Fin (q n)), Measurable (Y n j))
    (hIndep : ∀ n : ℕ, iIndepFun (Y n) (P : Measure Omega))
    (hLaw : ∀ (n : ℕ) (j : Fin (q n)),
      Measure.map (Y n j) (P : Measure Omega) = (F : Measure ℝ)),
    T21ConvergesInLaw P
      (⟨gaussianReal 0 d.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
      (fun (n : ℕ) (w : Omega) =>
        if s n = 0 then 0 else
          (∑ j : Fin (q n), Y n j w) / Real.sqrt (s n : ℝ))
      (fun x : ℝ => x) := by
  /- @proof-region region.target-node.session.aa184b1bc50e4044 begin -/
  classical
  intro Omega _ P F hMean hSecond hThird q s hs d hd hRatio Y hMeas hIndep hLaw
  let S : ℕ → Omega → ℝ := fun n w =>
    if s n = 0 then 0 else (∑ j : Fin (q n), Y n j w) / Real.sqrt (s n : ℝ)
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 d.toNNReal, inferInstance⟩
  have hS : ∀ n, Measurable (S n) := by
    intro n
    by_cases hn : s n = 0
    · simpa [S, hn] using (measurable_const : Measurable (fun _ : Omega => (0 : ℝ)))
    · simpa [S, hn] using
        (Finset.measurable_sum Finset.univ (fun j _ => hMeas n j)).div_const
          (Real.sqrt (s n : ℝ))
  refine ⟨fun n => (hS n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hG : G.map (measurable_id.aemeasurable) = G := by
    apply Subtype.ext
    exact Measure.map_id
  change Tendsto (fun n => P.map (hS n).aemeasurable) atTop
    (𝓝 (G.map measurable_id.aemeasurable))
  rw [hG]
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => (F : Measure ℝ))
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i w => w i
  have hZm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply i
  have hZi : iIndepFun Z μ := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ => (F : Measure ℝ))
      (X := fun _ => id) (fun _ => measurable_id)
  have hZlaw : ∀ i, Measure.map (Z i) μ = (F : Measure ℝ) :=
    fun i => Measure.infinitePi_map_eval _ i
  have hZid : ∀ i j, IdentDistrib (Z i) (Z j) μ μ :=
    fun i j => ⟨(hZm i).aemeasurable, (hZm j).aemeasurable, (hZlaw i).trans (hZlaw j).symm⟩
  have hZint (i : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ w, f (Z i w) ∂μ) = ∫ x, f x ∂(F : Measure ℝ) := by
    rw [← hZlaw i, integral_map (hZm i).aemeasurable hf.aestronglyMeasurable]
  have hZmean : ∀ i, (∫ w, Z i w ∂μ) = 0 := fun i =>
    (hZint i id measurable_id).trans hMean
  have hZsecond : ∀ i, (∫ w, Z i w ^ 2 ∂μ) = (1 : ℝ) ^ 2 := by
    intro i
    simpa using (hZint i (fun x => x ^ 2) (measurable_id.pow_const 2)).trans hSecond
  have hZthird : ∀ i, (∫ w, |Z i w| ^ 3 ∂μ) = ∫ x, |x| ^ 3 ∂(F : Measure ℝ) :=
    fun i => hZint i _ (measurable_id.abs.pow_const 3)
  have hZlp : ∀ i, MemLp (Z i) 3 μ := by
    intro i
    apply (integrable_norm_rpow_iff (hZm i).aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)).mp
    have hi := (integrable_map_measure
      (measurable_id.abs.pow_const 3).aestronglyMeasurable (hZm i).aemeasurable).mp
      (by rw [hZlaw i]; exact hThird)
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using hi
  let U : ℕ → (ℕ → ℝ) → ℝ :=
    Statlib.StatFoundation.Convergence.CLT.standardizedSum Z 1
  let H : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hUm : ∀ n, Measurable (U n) := by
    intro n
    exact (Finset.measurable_sum Finset.univ (fun j _ => hZm (j : Fin n))).div_const _
  let C : ProbabilityMeasure (ℕ → ℝ) := ⟨μ, inferInstance⟩
  have hCLT : Tendsto (fun n => C.map (hUm (n + 1)).aemeasurable) atTop (𝓝 H) := by
    obtain ⟨L, hL, hconv⟩ := Statlib.StatFoundation.Convergence.CLT.iid_central_limit_theorem
      (by norm_num : (0 : ℝ) < 1) hZm hZi hZid hZmean hZsecond hZthird hZlp
    have he : L = H := Statlib.StatFoundation.Convergence.probMeasure_eq_of_charFun_eq hL
    subst L
    exact hconv
  have hsR : Tendsto (fun n => (s n : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hs
  have hb : ∀ᶠ n in atTop, d / 2 < (q n : ℝ) / (s n : ℝ) :=
    hRatio.eventually (lt_mem_nhds (by linarith))
  have hspos : ∀ᶠ n in atTop, 0 < s n := hs.eventually (eventually_gt_atTop 0)
  have hq : Tendsto q atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hspos, hb, hsR.eventually (eventually_ge_atTop (b / (d / 2)))]
      with n hn hbn hsn
    have hd' : 0 < d / 2 := by positivity
    have hp : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast hn
    have h₁ := (lt_div_iff₀ hp).mp hbn
    have h₂ := (div_le_iff₀ hd').mp hsn
    linarith [mul_comm (d / 2) (s n : ℝ)]
  let L : ℕ → ProbabilityMeasure ℝ := fun n => C.map (hUm n).aemeasurable
  have hLq : Tendsto (fun n => L (q n)) atTop (𝓝 H) := by
    have hp : Tendsto (fun n => q n - 1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hq.eventually (eventually_ge_atTop (b + 1))] with n hn
      omega
    have hc := hCLT.comp hp
    apply hc.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
    have he : q n - 1 + 1 = q n := by omega
    change L (q n - 1 + 1) = L (q n)
    rw [he]
  have hJoint (n : ℕ) :
      Measure.map (fun (w : Omega) (j : Fin (q n)) => Y n j w) (P : Measure Omega) =
      Measure.map (fun (w : ℕ → ℝ) (j : Fin (q n)) => Z j w) μ := by
    have hY := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hMeas n j).aemeasurable)).mp (hIndep n)
    have hZ := (iIndepFun_iff_map_fun_eq_pi_map
      (fun j : Fin (q n) => (hZm j).aemeasurable)).mp (hZi.precomp Fin.val_injective)
    rw [hY, hZ]
    congr 1
    funext j
    rw [hLaw n j, hZlaw j]
  let a : ℕ → ℝ := fun n => Real.sqrt ((q n : ℝ) / (s n : ℝ))
  have ha : Tendsto a atTop (𝓝 (Real.sqrt d)) :=
    (Real.continuous_sqrt.tendsto d).comp hRatio
  let D : ℝ → ProbabilityMeasure ℝ := fun r => ⟨Measure.dirac r, inferInstance⟩
  have hD : Tendsto (fun n => D (a n)) atTop (𝓝 (D (Real.sqrt d))) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ x, f x ∂Measure.dirac (a n)) atTop
      (𝓝 (∫ x, f x ∂Measure.dirac (Real.sqrt d)))
    simp only [integral_dirac]
    exact (f.continuous.tendsto _).comp ha
  have hProd : Tendsto (fun n => (L (q n)).prod (D (a n))) atTop
      (𝓝 (H.prod (D (Real.sqrt d)))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (H, D (Real.sqrt d))).comp
      (hLq.prodMk_nhds hD)
  let m : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  have hm : Continuous m := continuous_fst.mul continuous_snd
  have hScaled (M : ProbabilityMeasure ℝ) (r : ℝ) :
      ((M.prod (D r)).map hm.measurable.aemeasurable : Measure ℝ) =
        Measure.map (fun x : ℝ => x * r) (M : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map m ((M : Measure ℝ).prod (Measure.dirac r)) = _
    have hp : Measurable (fun x : ℝ => (x, r)) := measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac]
    exact Measure.map_map hm.measurable hp
  have hTarget : (H.prod (D (Real.sqrt d))).map hm.measurable.aemeasurable = G := by
    apply Subtype.ext
    refine (hScaled H (Real.sqrt d)).trans ?_
    change Measure.map (fun x : ℝ => x * Real.sqrt d) (gaussianReal 0 1) =
      gaussianReal 0 d.toNNReal
    rw [gaussianReal_map_mul_const, mul_zero, mul_one]
    congr 1
    apply Subtype.ext
    rw [Real.toNNReal_of_nonneg hd.le]
    exact Real.sq_sqrt hd.le
  have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd hm
  rw [hTarget] at hconv
  apply hconv.congr'
  filter_upwards [hspos, hq.eventually (eventually_gt_atTop 0)] with n hsn hqn
  apply Subtype.ext
  refine (hScaled (L (q n)) (a n)).trans ?_
  change Measure.map (fun x : ℝ => x * a n) (Measure.map (U (q n)) μ) =
    Measure.map (S n) (P : Measure Omega)
  have ham : Measurable (fun x : ℝ => x * a n) := measurable_id.mul_const _
  rw [Measure.map_map ham (hUm (q n))]
  let f : (Fin (q n) → ℝ) → ℝ := fun x => (∑ j, x j) / Real.sqrt (s n : ℝ)
  have hf : Measurable f :=
    (Finset.measurable_sum Finset.univ (fun j _ => measurable_pi_apply j)).div_const _
  have hleft : (fun x : ℝ => x * a n) ∘ U (q n) =
      f ∘ (fun (w : ℕ → ℝ) (j : Fin (q n)) => Z j w) := by
    funext w
    have hqR : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hqn
    have hsR' : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast hsn
    have hqr : Real.sqrt (q n : ℝ) ≠ 0 := by positivity
    have hsr : Real.sqrt (s n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, U, a, Statlib.StatFoundation.Convergence.CLT.standardizedSum,
      one_mul, f, Real.sqrt_div (le_of_lt hqR)]
    field_simp
  have hright : S n = f ∘ (fun (w : Omega) (j : Fin (q n)) => Y n j w) := by
    funext w
    simp [S, f, Nat.ne_of_gt hsn]
  rw [hleft, hright, ← Measure.map_map hf (measurable_pi_lambda _ (fun j => hZm j)),
    ← Measure.map_map hf (measurable_pi_lambda _ (hMeas n)), hJoint n]
  /- @proof-region region.target-node.session.aa184b1bc50e4044 end -/

end Statlib.Imported

