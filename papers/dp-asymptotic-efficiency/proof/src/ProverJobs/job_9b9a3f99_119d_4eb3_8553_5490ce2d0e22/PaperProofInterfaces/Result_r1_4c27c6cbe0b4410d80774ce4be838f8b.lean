import Lean
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Vocabulary
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.ProvedNodes
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Base

namespace PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions

theorem paper_156c0183d48647038cb71783d616c931
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef) :
    let P0 : Measure X := (P theta0 : Measure X)
    ∃ parts : ℕ → PositivePartition P0,
      let sp : ℕ → X → Vec p := fun j => partitionScore (parts j) score
      let info : ℕ → Matrix (Fin p) (Fin p) ℝ := fun j => partitionInformation (parts j) score
      (∀ j : ℕ, RefinesAE (parts (j + 1)) (parts j)) ∧
      Tendsto (fun j : ℕ => eLpNorm (fun x : X => sp j x - score x) 2 P0) atTop (𝓝 0) ∧
      (∀ j : ℕ, info j = fisher P0 (sp j)) ∧
      (∀ j : ℕ, (info (j + 1) - info j).PosSemidef) ∧
      Tendsto info atTop (𝓝 (fisher P0 score)) ∧
      (∀ᶠ j in atTop, (info j).PosDef)
:= by
  /- @proof-region region.root.f771ae4c9315 begin -/
  let P0 : Measure X := (P theta0 : Measure X)
  letI : IsProbabilityMeasure P0 := by dsimp [P0]; infer_instance
  have hs : Integrable score P0 := hscoreL2.integrable (by norm_num)
  obtain ⟨G, parts, hmono, hle, hsup, href, hae⟩ :=
    positive_exhaustive_partitions_081482fd (P theta0) score hs
  let F : Filtration ℕ (inferInstance : MeasurableSpace X) := ⟨G, hmono, hle⟩
  let T : ℕ → X → Vec p := fun j => condExp (F j) P0 score
  have hTae (j : ℕ) : partitionScore (parts j) score =ᵐ[P0] T j := hae j
  have hT : Tendsto (fun j : ℕ => eLpNorm (fun x => T j x - score x) 2 P0)
      atTop (𝓝 0) :=
    exhaustive_conditional_scores_l2_65b965a7 P0 F hsup score hscore hscoreL2
  have hsp : Tendsto (fun j : ℕ =>
      eLpNorm (fun x => partitionScore (parts j) score x - score x) 2 P0) atTop (𝓝 0) := by
    convert hT using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hTae j] with x hx
    rw [hx]
  have hinfo (j : ℕ) : partitionInformation (parts j) score =
      fisher P0 (partitionScore (parts j) score) :=
    partition_information_moments_42ecb88d (parts j) score hs
  have hinfoT (j : ℕ) : partitionInformation (parts j) score = fisher P0 (T j) := by
    rw [hinfo]
    ext i k
    apply integral_congr_ae
    filter_upwards [hTae j] with x hx
    change partitionScore (parts j) score x i * partitionScore (parts j) score x k =
      T j x i * T j x k
    rw [hx]
  have hTL2 (j : ℕ) : MemLp (T j) 2 P0 := hscoreL2.condExp
  let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun j => partitionInformation (parts j) score
  have hHerm (j : ℕ) : (M j).IsHermitian := by
    change (partitionInformation (parts j) score).IsHermitian
    rw [hinfoT j]
    ext i k
    change star (∫ x, T j x k * T j x i ∂P0) = ∫ x, T j x i * T j x k ∂P0
    simp [mul_comm]
  let C (i : Fin p) : Vec p →L[ℝ] ℝ := EuclideanSpace.proj i
  let D (a : Fin p → ℝ) : Vec p →L[ℝ] ℝ := ∑ i, a i • C i
  have hD (a : Fin p → ℝ) (v : Vec p) : D a v = ∑ i, a i * v i := by
    simp [D, C]
  have hInner {f g : X → ℝ} (hf : MemLp f 2 P0) (hg : MemLp g 2 P0) :
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂P0 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, RCLike.inner_apply, mul_comm]
  have hSq {f : X → ℝ} (hf : MemLp f 2 P0) :
      (∫ x, f x * f x ∂P0) = (eLpNorm f 2 P0).toReal ^ 2 := by
    rw [← hInner hf hf, real_inner_self_eq_norm_sq, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hQuad (f : X → Vec p) (hf : MemLp f 2 P0) (a : Fin p → ℝ) :
      a ⬝ᵥ (fisher P0 f).mulVec a = ∫ x, D a (f x) * D a (f x) ∂P0 := by
    have hint (i k : Fin p) : Integrable (fun x => f x i * f x k) P0 :=
      (hf.continuousLinearMap_comp (C i)).integrable_mul (hf.continuousLinearMap_comp (C k))
    have hw (i k : Fin p) : Integrable (fun x => (a i * a k) * (f x i * f x k)) P0 :=
      (hint i k).const_mul _
    calc
      _ = ∑ i : Fin p, ∑ k : Fin p, (a i * a k) * (∫ x, f x i * f x k ∂P0) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, fisher]
        congr 1
        funext i
        congr 1
        funext k
        ring
      _ = ∫ x, ∑ i : Fin p, ∑ k : Fin p, (a i * a k) * (f x i * f x k) ∂P0 := by
        rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hw i k))]
        congr 1
        funext i
        rw [integral_finset_sum _ (fun k _ => hw i k)]
        simp_rw [integral_const_mul]
      _ = _ := by
        congr 1
        funext x
        simp only [hD, Finset.sum_mul, Finset.mul_sum]
        congr 1
        funext i
        congr 1
        funext k
        ring
  have hQ (j : ℕ) (a : Fin p → ℝ) : a ⬝ᵥ (M j).mulVec a =
      (eLpNorm (fun x => D a (T j x)) 2 P0).toReal ^ 2 := by
    change a ⬝ᵥ (partitionInformation (parts j) score).mulVec a = _
    rw [hinfoT j, hQuad _ (hTL2 j), hSq ((hTL2 j).continuousLinearMap_comp (D a))]
  have hpsd (j : ℕ) : (M j).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm j, fun a => ?_⟩
    simpa only [star_trivial, hQ] using (sq_nonneg (eLpNorm (fun x => D a (T j x)) 2 P0).toReal)
  have hinc (j : ℕ) : (M (j + 1) - M j).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(hHerm _).sub (hHerm _), fun a => ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hQ, hQ, sub_nonneg]
    let u : ℕ → X → ℝ := fun k x => D a (T k x)
    let y : X → ℝ := fun x => D a (score x)
    have hu (k : ℕ) : u k =ᵐ[P0] condExp (F k) P0 y :=
      ContinuousLinearMap.comp_condExp_comm hs (D a)
    have hstep : condExp (F j) P0 (u (j + 1)) =ᵐ[P0] u j :=
      ((condExp_congr_ae (hu (j + 1))).trans
        (F.condExp_condExp y (Nat.le_succ j))).trans (hu j).symm
    have hleNorm : eLpNorm (u j) 2 P0 ≤ eLpNorm (u (j + 1)) 2 P0 := by
      rw [← eLpNorm_congr_ae hstep]
      exact eLpNorm_condExp_le
    have hleReal : (eLpNorm (u j) 2 P0).toReal ≤ (eLpNorm (u (j + 1)) 2 P0).toReal :=
      ENNReal.toReal_mono ((hTL2 (j + 1)).continuousLinearMap_comp (D a)).eLpNorm_ne_top hleNorm
    change (eLpNorm (u j) 2 P0).toReal ^ 2 ≤ (eLpNorm (u (j + 1)) 2 P0).toReal ^ 2
    gcongr
  have hconv : Tendsto M atTop (𝓝 (fisher P0 score)) := by
    letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hv : Tendsto (fun j => (hTL2 j).toLp (T j)) atTop (𝓝 (hscoreL2.toLp score)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have heq (j : ℕ) : ‖(hTL2 j).toLp (T j) - hscoreL2.toLp score‖ =
          (eLpNorm (fun x => T j x - score x) 2 P0).toReal := by
        rw [← MemLp.toLp_sub, Lp.norm_def,
          eLpNorm_congr_ae ((hTL2 j).sub hscoreL2).coeFn_toLp]
        rfl
      simpa only [heq, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hT
    have hMap (i : Fin p) (f : X → Vec p) (hf : MemLp f 2 P0) :
        (C i).compLpL 2 P0 (hf.toLp f) =
          (hf.continuousLinearMap_comp (C i)).toLp (fun x => f x i) := by
      apply Lp.ext
      filter_upwards [(C i).coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
        (hf.continuousLinearMap_comp (C i)).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, h₂]
      exact h₃.symm
    have hc (i : Fin p) := ((C i).compLpL 2 P0).continuous.tendsto
      (hscoreL2.toLp score) |>.comp hv
    have hentry (f : X → Vec p) (hf : MemLp f 2 P0) (i k : Fin p) :
        inner ℝ ((C i).compLpL 2 P0 (hf.toLp f)) ((C k).compLpL 2 P0 (hf.toLp f)) =
          fisher P0 f i k := by
      rw [hMap, hMap, hInner]
      rfl
    change Tendsto (fun j i k => M j i k) atTop (𝓝 (fun i k => fisher P0 score i k))
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [Function.comp_def, hentry, M, hinfoT] using (hc i).inner (hc k) (𝕜 := ℝ)
  have hev : ∀ᶠ j in atTop, (M j).PosDef := by
    have hd : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A.det) := by
      simp only [Matrix.det_apply]
      fun_prop
    have hz : (fisher P0 score).det ≠ 0 := by
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hFisher.isUnit)
    filter_upwards [(hd.continuousAt.tendsto.comp hconv).eventually_ne hz] with j hj
    exact (hpsd j).posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hj))
  exact ⟨parts, href, hsp, hinfo, hinc, hconv, hev⟩
  /- @proof-region region.root.f771ae4c9315 end -/

end Statlib.Imported

