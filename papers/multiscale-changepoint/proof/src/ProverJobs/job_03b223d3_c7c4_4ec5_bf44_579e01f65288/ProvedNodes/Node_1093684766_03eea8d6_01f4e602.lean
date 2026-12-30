import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2952810270_895df0cf_d085cc5c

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
theorem joint_block_grid_clt_03eea8d6 : ∀ {OmegaData : Type*} [MeasurableSpace OmegaData]
    (P : ProbabilityMeasure OmegaData)
    (b : ℕ) (hb : 0 < b)
    (m : ℕ → Fin b → ℕ)
    (X : (n : ℕ) → (k : Fin b) → Fin (m n k) → OmegaData → ℝ)
    (hXMeas : ∀ (n : ℕ) (k : Fin b) (i : Fin (m n k)), Measurable (X n k i))
    (hXIndep : ∀ n : ℕ, iIndepFun
      (fun j : Sigma (fun k : Fin b => Fin (m n k)) => X n j.1 j.2)
      (P : Measure OmegaData))
    (F : Fin b → ProbabilityMeasure ℝ)
    (hXLaw : ∀ (n : ℕ) (k : Fin b) (i : Fin (m n k)),
      Measure.map (X n k i) (P : Measure OmegaData) = (F k : Measure ℝ))
    (hMean : ∀ k : Fin b, (∫ x : ℝ, x ∂(F k : Measure ℝ)) = 0)
    (hSecond : ∀ k : Fin b, (∫ x : ℝ, x ^ (2 : ℕ) ∂(F k : Measure ℝ)) = 1)
    (hThird : ∀ k : Fin b, Integrable (fun x : ℝ => |x| ^ (3 : ℕ)) (F k : Measure ℝ))
    (hm : ∀ k : Fin b, Tendsto (fun n : ℕ => m n k) atTop atTop)
    (h : Fin b → ℕ) (hh : ∀ k : Fin b, 0 < h k)
    (u : (k : Fin b) → Fin (h k + 1) → ℝ)
    (huZero : ∀ k : Fin b, u k 0 = 0)
    (huOne : ∀ k : Fin b, u k (Fin.last (h k)) = 1)
    (huStrict : ∀ k : Fin b, StrictMono (u k)),
    let Gap := Sigma (fun k : Fin b => Fin (h k))
    let increments : ℕ → OmegaData → Gap → ℝ := fun n w g =>
      (∑ i : Fin (m n g.1),
        if Nat.floor ((m n g.1 : ℝ) * u g.1 g.2.castSucc) ≤ i.val ∧
            i.val < Nat.floor ((m n g.1 : ℝ) * u g.1 g.2.succ)
        then X n g.1 i w else 0) / Real.sqrt (m n g.1 : ℝ)
    let gaussians : Gap → ProbabilityMeasure ℝ := fun g =>
      ⟨gaussianReal 0 (u g.1 g.2.succ - u g.1 g.2.castSucc).toNNReal, inferInstance⟩
    Tendsto (fun n : ℕ => P.map (f := increments n) (by
      apply Measurable.aemeasurable
      apply measurable_pi_lambda
      intro g
      dsimp only [increments]
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro i _
      split
      · exact hXMeas n g.1 i
      · exact measurable_const)) atTop (𝓝 (ProbabilityMeasure.pi gaussians)) := by
  /- @proof-region region.target-node.session.6a5ee5d7d55abe4b begin -/
  intro Ω _ P b hb m X hXMeas hXIndep F hXLaw hMean hSecond hThird hm h hh u huZero huOne huStrict
  intro Gap increments gaussians
  have hmeas : ∀ n g, Measurable (fun w => increments n w g) := by
    intro n g
    dsimp only [increments]
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    split
    · exact hXMeas n g.1 i
    · exact measurable_const
  let μ : ℕ → Gap → ProbabilityMeasure ℝ := fun n g => P.map (hmeas n g).aemeasurable
  let lo (n : ℕ) (g : Gap) := Nat.floor ((m n g.1 : ℝ) * u g.1 g.2.castSucc)
  let hi (n : ℕ) (g : Gap) := Nat.floor ((m n g.1 : ℝ) * u g.1 g.2.succ)
  have hgrid : ∀ k j, 0 ≤ u k j ∧ u k j ≤ 1 := by
    intro k j
    constructor
    · rw [← huZero k]
      apply (huStrict k).monotone
      change 0 ≤ j.val
      omega
    · rw [← huOne k]
      apply (huStrict k).monotone
      change j.val ≤ h k
      omega
  have hgap : ∀ g : Gap, 0 < u g.1 g.2.succ - u g.1 g.2.castSucc := by
    intro g
    apply sub_pos.mpr
    apply huStrict g.1
    change g.2.val < g.2.val + 1
    omega
  have hlohi : ∀ n g, lo n g ≤ hi n g := by
    intro n g
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (sub_pos.mp (hgap g)).le (by positivity)
  have hhim : ∀ n g, hi n g ≤ m n g.1 := by
    intro n g
    have he : (m n g.1 : ℝ) * u g.1 g.2.succ ≤ (m n g.1 : ℝ) := by
      calc
        _ ≤ (m n g.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hgrid _ _).2 (by positivity)
        _ = _ := mul_one _
    simpa [hi] using Nat.floor_mono he
  let q (n : ℕ) (g : Gap) := hi n g - lo n g
  let idx (n : ℕ) (g : Gap) (j : Fin (q n g)) : Fin (m n g.1) :=
    ⟨lo n g + j.val, by
      have hj := j.isLt
      change j.val < hi n g - lo n g at hj
      have := hhim n g
      omega⟩
  have hidx (n : ℕ) (g : Gap) (j : Fin (q n g)) :
      lo n g ≤ (idx n g j).val ∧ (idx n g j).val < hi n g := by
    have hj := j.isLt
    change j.val < hi n g - lo n g at hj
    change lo n g ≤ lo n g + j.val ∧ lo n g + j.val < hi n g
    omega
  have hidxInj (n : ℕ) (g : Gap) : Function.Injective (idx n g) := by
    intro i j hij
    have he := congrArg Fin.val hij
    change lo n g + i.val = lo n g + j.val at he
    exact Fin.ext (by omega)
  have hsum (n : ℕ) (g : Gap) (w : Ω) :
      (∑ j : Fin (q n g), X n g.1 (idx n g j) w) =
      ∑ i : Fin (m n g.1), if lo n g ≤ i.val ∧ i.val < hi n g then X n g.1 i w else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => idx n g j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx n g j⟩
    · intro i _ j _ he
      exact hidxInj n g he
    · intro i hiMem
      have hiRange := (Finset.mem_filter.mp hiMem).2
      let j : Fin (q n g) := ⟨i.val - lo n g, by
        change i.val - lo n g < hi n g - lo n g
        omega⟩
      refine ⟨j, Finset.mem_univ _, Fin.ext ?_⟩
      change lo n g + (i.val - lo n g) = i.val
      omega
    · intros
      rfl
  have hMarginal : ∀ g, Tendsto (fun n => μ n g) atTop (𝓝 (gaussians g)) := by
    intro g
    let d := u g.1 g.2.succ - u g.1 g.2.castSucc
    have hmR : Tendsto (fun n => (m n g.1 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hm g.1)
    have hinv : Tendsto (fun n => (m n g.1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hmR
    have hpos : ∀ᶠ n in atTop, 0 < m n g.1 := by
      filter_upwards [(tendsto_atTop.1 (hm g.1)) 1] with n hn
      omega
    have hqerr (n : ℕ) : (m n g.1 : ℝ) * d - 1 ≤ (q n g : ℝ) ∧
        (q n g : ℝ) ≤ (m n g.1 : ℝ) * d + 1 := by
      have ha : (lo n g : ℝ) ≤ (m n g.1 : ℝ) * u g.1 g.2.castSucc :=
        Nat.floor_le (mul_nonneg (by positivity) (hgrid _ _).1)
      have hb' : (hi n g : ℝ) ≤ (m n g.1 : ℝ) * u g.1 g.2.succ :=
        Nat.floor_le (mul_nonneg (by positivity) (hgrid _ _).1)
      have ha' : (m n g.1 : ℝ) * u g.1 g.2.castSucc < (lo n g : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb'' : (m n g.1 : ℝ) * u g.1 g.2.succ < (hi n g : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [show (q n g : ℝ) = (hi n g : ℝ) - (lo n g : ℝ) by
        change (↑(hi n g - lo n g) : ℝ) = _
        exact Nat.cast_sub (hlohi n g)]
      dsimp only [d]
      rw [mul_sub]
      constructor <;> linarith
    have hRatio : Tendsto (fun n => (q n g : ℝ) / (m n g.1 : ℝ)) atTop (𝓝 d) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n => d - (m n g.1 : ℝ)⁻¹) (h := fun n => d + (m n g.1 : ℝ)⁻¹)
        ?_ ?_ ?_ ?_
      · simpa only [sub_zero] using tendsto_const_nhds.sub hinv
      · simpa only [add_zero] using tendsto_const_nhds.add hinv
      · filter_upwards [hpos] with n hn
        have hr : (0 : ℝ) < (m n g.1 : ℝ) := by exact_mod_cast hn
        apply (le_div_iff₀ hr).2
        have he : (m n g.1 : ℝ)⁻¹ * (m n g.1 : ℝ) = 1 := inv_mul_cancel₀ hr.ne'
        rw [sub_mul, he, mul_comm d]
        exact (hqerr n).1
      · filter_upwards [hpos] with n hn
        have hr : (0 : ℝ) < (m n g.1 : ℝ) := by exact_mod_cast hn
        apply (div_le_iff₀ hr).2
        have he : (m n g.1 : ℝ)⁻¹ * (m n g.1 : ℝ) = 1 := inv_mul_cancel₀ hr.ne'
        rw [add_mul, he, mul_comm d]
        exact (hqerr n).2
    let Y (n : ℕ) (j : Fin (q n g)) := X n g.1 (idx n g j)
    have hYIndep : ∀ n, iIndepFun (Y n) (P : Measure Ω) := by
      intro n
      let e (j : Fin (q n g)) : Sigma (fun k : Fin b => Fin (m n k)) := ⟨g.1, idx n g j⟩
      have he : Function.Injective e := by
        intro i j hij
        apply hidxInj n g
        have hv := congrArg (fun p : Sigma (fun k : Fin b => Fin (m n k)) => p.2.val) hij
        exact Fin.ext hv
      exact (hXIndep n).precomp he
    obtain ⟨hY, hZ, hCLT⟩ := scalar_triangular_iid_clt_895df0cf P (F g.1)
      (hMean g.1) (hSecond g.1) (hThird g.1) (fun n => q n g) (fun n => m n g.1)
      (hm g.1) d (hgap g) hRatio Y (fun n j => hXMeas n g.1 (idx n g j)) hYIndep
      (fun n j => hXLaw n g.1 (idx n g j))
    have hlim : (gaussians g).map hZ = gaussians g := by
      apply Subtype.ext
      exact Measure.map_id
    rw [hlim] at hCLT
    refine hCLT.congr' ?_
    filter_upwards [hpos] with n hn
    apply Subtype.ext
    change Measure.map (fun w => if m n g.1 = 0 then 0 else
      (∑ j, Y n j w) / Real.sqrt (m n g.1 : ℝ)) (P : Measure Ω) =
        Measure.map (fun w => increments n w g) (P : Measure Ω)
    apply congrArg (fun f : Ω → ℝ => Measure.map f (P : Measure Ω))
    funext w
    rw [if_neg (Nat.ne_of_gt hn)]
    change (∑ j : Fin (q n g), X n g.1 (idx n g j) w) / Real.sqrt (m n g.1 : ℝ) = _
    rw [hsum]
  have hIndep : ∀ n, iIndepFun (fun g w => increments n w g) (P : Measure Ω) := by
    intro n
    let J := Sigma (fun g : Gap => Fin (q n g))
    let e (j : J) : Sigma (fun k : Fin b => Fin (m n k)) := ⟨j.1.1, idx n j.1 j.2⟩
    have he : Function.Injective e := by
      rintro ⟨⟨k, l⟩, i⟩ ⟨⟨k', l'⟩, i'⟩ heq
      have hk : k = k' := congrArg Sigma.fst heq
      subst k'
      have hv := congrArg (fun p : Sigma (fun k : Fin b => Fin (m n k)) => p.2.val) heq
      change (idx n ⟨k,l⟩ i).val = (idx n ⟨k,l'⟩ i').val at hv
      have horder (a a' : Fin (h k)) (haa' : a < a') : hi n ⟨k,a⟩ ≤ lo n ⟨k,a'⟩ := by
        apply Nat.floor_mono
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (huStrict k).monotone
        change a.val + 1 ≤ a'.val
        exact haa'
      have hl : l = l' := by
        rcases lt_trichotomy l l' with hlt | heq' | hgt
        · have h₁ := (hidx n ⟨k,l⟩ i).2
          have h₂ := (hidx n ⟨k,l'⟩ i').1
          have h₃ := horder l l' hlt
          omega
        · exact heq'
        · have h₁ := (hidx n ⟨k,l'⟩ i').2
          have h₂ := (hidx n ⟨k,l⟩ i).1
          have h₃ := horder l' l hgt
          omega
      subst l'
      have hii : i = i' := hidxInj n ⟨k,l⟩ (Fin.ext hv)
      subst i'
      rfl
    let U (w : Ω) (g : Gap) (j : Fin (q n g)) := X n g.1 (idx n g j) w
    have hU : iIndepFun (fun j : J => fun w => U w j.1 j.2) (P : Measure Ω) :=
      (hXIndep n).precomp he
    have hUm : ∀ (j : J), Measurable (fun w => U w j.1 j.2) :=
      fun j => hXMeas n j.1.1 (idx n j.1 j.2)
    let L (g : Gap) (_ : Fin (q n g)) : Measure ℝ := F g.1
    letI (g : Gap) (j : Fin (q n g)) : IsProbabilityMeasure (L g j) := by
      dsimp only [L]
      infer_instance
    let Q : Measure ((g : Gap) → Fin (q n g) → ℝ) :=
      Measure.infinitePi (fun g => Measure.infinitePi (L g))
    haveI : IsProbabilityMeasure Q := by
      dsimp only [Q]
      infer_instance
    let flat (z : (g : Gap) → Fin (q n g) → ℝ) (j : J) := z j.1 j.2
    have hflatj (j : J) : Measurable (fun z => flat z j) :=
      (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
    have hflat : Measurable flat := measurable_pi_lambda flat hflatj
    have hUi : Measurable (fun w => flat (U w)) := measurable_pi_lambda _ hUm
    have hQi : iIndepFun (fun j : J => fun z => flat z j) Q :=
      iIndepFun_uncurry_infinitePi (X := fun _ _ => id) L (fun _ _ => measurable_id)
    have hQj (j : J) : Measure.map (fun z => flat z j) Q = L j.1 j.2 := by
      change Measure.map ((fun z : Fin (q n j.1) → ℝ => z j.2) ∘
        (fun z : (g : Gap) → Fin (q n g) → ℝ => z j.1)) Q = _
      rw [← Measure.map_map (measurable_pi_apply j.2) (measurable_pi_apply j.1)]
      change Measure.map (fun z => z j.2)
        (Measure.map (fun z => z j.1) (Measure.infinitePi (fun g => Measure.infinitePi (L g)))) = _
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hsame : Measure.map (fun w => flat (U w)) (P : Measure Ω) = Measure.map flat Q := by
      calc
        _ = Measure.pi (fun j : J => Measure.map (fun w => U w j.1 j.2) (P : Measure Ω)) :=
          (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hUm j).aemeasurable)).mp hU
        _ = Measure.pi (fun j : J => Measure.map (fun z => flat z j) Q) := by
          congr 1
          funext j
          rw [hQj]
          exact hXLaw n j.1.1 (idx n j.1 j.2)
        _ = _ := ((iIndepFun_iff_map_fun_eq_pi_map (fun j => (hflatj j).aemeasurable)).mp hQi).symm
    let S (g : Gap) (v : Fin (q n g) → ℝ) := (∑ j, v j) / Real.sqrt (m n g.1 : ℝ)
    have hS (g : Gap) : Measurable (S g) := by
      apply Measurable.div_const
      exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
    let H (v : J → ℝ) (g : Gap) := S g (fun j => v ⟨g, j⟩)
    have hH (g : Gap) : Measurable (fun v => H v g) :=
      (hS g).comp (measurable_pi_lambda _ (fun j => measurable_pi_apply (⟨g, j⟩ : J)))
    have hHH : Measurable H := measurable_pi_lambda H hH
    have hInc (w : Ω) (g : Gap) : increments n w g = H (flat (U w)) g := by
      change (∑ i : Fin (m n g.1), if lo n g ≤ i.val ∧ i.val < hi n g then X n g.1 i w else 0) /
          Real.sqrt (m n g.1 : ℝ) =
        (∑ j : Fin (q n g), X n g.1 (idx n g j) w) / Real.sqrt (m n g.1 : ℝ)
      rw [hsum]
    have hJoint : Measure.map (increments n) (P : Measure Ω) =
        Measure.map (fun z g => S g (z g)) Q := by
      have hEq : increments n = H ∘ (fun w => flat (U w)) := by
        funext w g
        exact hInc w g
      rw [hEq, ← Measure.map_map hHH hUi, hsame, Measure.map_map hHH hflat]
      rfl
    have hEach (g : Gap) : Measure.map (fun w => increments n w g) (P : Measure Ω) =
        Measure.map (fun z => S g (z g)) Q := by
      have hEq : (fun w => increments n w g) = (fun v => H v g) ∘ (fun w => flat (U w)) :=
        funext (fun w => hInc w g)
      rw [hEq, ← Measure.map_map (hH g) hUi, hsame, Measure.map_map (hH g) hflat]
      rfl
    have hSI : iIndepFun (fun g z => S g (z g)) Q := iIndepFun_infinitePi hS
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun g => (hmeas n g).aemeasurable)).mpr
    rw [hJoint]
    calc
      _ = Measure.pi (fun g : Gap => Measure.map (fun z => S g (z g)) Q) :=
        (iIndepFun_iff_map_fun_eq_pi_map
          (fun g => ((hS g).comp (measurable_pi_apply g)).aemeasurable)).mp hSI
      _ = _ := congrArg Measure.pi (funext (fun g => (hEach g).symm))
  have hProduct : Tendsto (fun n => ProbabilityMeasure.pi (μ n)) atTop
      (𝓝 (ProbabilityMeasure.pi gaussians)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hMarginal)
  convert hProduct using 1
  funext n
  apply Subtype.ext
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun g => (hmeas n g).aemeasurable)).mp (hIndep n)
  /- @proof-region region.target-node.session.6a5ee5d7d55abe4b end -/

end Statlib.Imported

