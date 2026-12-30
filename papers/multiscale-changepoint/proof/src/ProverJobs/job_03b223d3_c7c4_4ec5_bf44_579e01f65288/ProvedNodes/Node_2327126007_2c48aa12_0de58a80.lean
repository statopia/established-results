import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_1093684766_03eea8d6_01f4e602
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2429988973_a4b2f0a8_5757925d
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2443922889_5dadccb4_ce887b21
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_3646306175_9844a7e1_802490a5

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
theorem fixed_relative_scale_limit_2c48aa12 : ∀ {OmegaData OmegaB : Type*} [MeasurableSpace OmegaData] [MeasurableSpace OmegaB]
    (P : ProbabilityMeasure OmegaData) (Q : ProbabilityMeasure OmegaB)
    (B : ℝ≥0 → OmegaB → ℝ) (hB : T21StandardBrownian (Q : Measure OmegaB) B)
    (b : ℕ) (hb : 1 ≤ b)
    (a : Fin (b + 1) → ℝ)
    (haZero : a 0 = 0) (haLast : a (Fin.last b) = 1) (haStrict : StrictMono a)
    (m : ℕ → Fin b → ℕ)
    (hRowSize : ∀ n : ℕ, 0 < n → (∑ k : Fin b, m n k) = n)
    (X : (n : ℕ) → (k : Fin b) → Fin (m n k) → OmegaData → ℝ)
    (hXMeas : ∀ (n : ℕ), 0 < n → ∀ (k : Fin b) (i : Fin (m n k)),
      Measurable (X n k i))
    (hXIndep : ∀ n : ℕ, 0 < n → iIndepFun
      (fun j : Sigma (fun k : Fin b => Fin (m n k)) => X n j.1 j.2)
      (P : Measure OmegaData))
    (F : Fin b → ProbabilityMeasure ℝ)
    (hXLaw : ∀ (n : ℕ), 0 < n → ∀ (k : Fin b) (i : Fin (m n k)),
      Measure.map (X n k i) (P : Measure OmegaData) = (F k : Measure ℝ))
    (hMean : ∀ k : Fin b, (∫ x : ℝ, x ∂(F k : Measure ℝ)) = 0)
    (hSecond : ∀ k : Fin b, (∫ x : ℝ, x ^ (2 : ℕ) ∂(F k : Measure ℝ)) = 1)
    (hFourth : ∀ k : Fin b, Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) (F k : Measure ℝ))
    (hRatio : ∀ k : Fin b, Tendsto (fun n : ℕ => (m n k : ℝ) / (n : ℝ))
      atTop (𝓝 (a k.succ - a k.castSucc)))
    (d : ℝ) (hdPos : 0 < d) (hdLt : d < 1),
    let L : Fin b → ℝ := fun k => a k.succ - a k.castSucc
    let penalty (x : ℝ) : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / x))
    let D : ℕ → OmegaData → ℝ := fun n w =>
      if 0 < n then
        sSup {z : ℝ | ∃ (k : Fin b) (i j : Fin (m n k)),
          let len : ℝ := ((j.val - i.val + 1 : ℕ) : ℝ)
          i ≤ j ∧ d ≤ len / (m n k : ℝ) ∧
          z = |(Finset.Icc i j).sum (fun l : Fin (m n k) => X n k l w)| /
            Real.sqrt len - penalty (len / (n : ℝ))}
      else 0
    let S : OmegaB → ℝ := fun w =>
      ⨆ k : Fin b,
        let scores : Set ℝ := {z : ℝ | ∃ s t : ℝ,
          a k.castSucc ≤ s ∧ s < t ∧ t ≤ a k.succ ∧ d * L k ≤ t - s ∧
          z = |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - penalty (t - s)}
        (sSup ((fun z : ℝ => (z : EReal)) '' scores)).toReal
    T21ConvergesInLaw P Q D S := by
  /- @proof-region region.target-node.session.c6047ba2a9ef636e begin -/
  classical
  intro OmegaData OmegaB instData instB P Q B hB b hb a haZero haLast haStrict
    m hRowSize X hXMeas hXIndep F hXLaw hMean hSecond hFourth hRatio d hdPos hdLt
  intro L penalty D S
  have haNonneg (i : Fin (b + 1)) : 0 ≤ a i := by
    simpa only [haZero] using haStrict.monotone (Fin.zero_le i)
  have haLeOne (i : Fin (b + 1)) : a i ≤ 1 := by
    simpa only [haLast] using haStrict.monotone (Fin.le_last i)
  have haStep (k : Fin b) : a k.castSucc < a k.succ := haStrict Fin.castSucc_lt_succ
  have hLPos (k : Fin b) : 0 < L k := sub_pos.mpr (haStep k)
  have hLLeOne (k : Fin b) : L k ≤ 1 := by
    dsimp [L]
    linarith [haNonneg k.castSucc, haLeOne k.succ]
  have hS : AEMeasurable S (Q : Measure OmegaB) := by
    apply AEMeasurable.iSup
    intro k
    exact ((brownian_scan_representation_a4b2f0a8 Q B hB (a k.castSucc) (a k.succ)
      (haNonneg k.castSucc) (haStep k) (haLeOne k.succ)).2.2.2.2.1 d hdPos hdLt).1
  have hD (n : ℕ) : Measurable (D n) := by
    by_cases hn : 0 < n
    · let I := {p : Sigma (fun k : Fin b => Fin (m n k) × Fin (m n k)) //
        p.2.1 ≤ p.2.2 ∧ d ≤ ((p.2.2.val - p.2.1.val + 1 : ℕ) : ℝ) / (m n p.1 : ℝ)}
      let score (p : I) (w : OmegaData) : ℝ :=
        let k := p.val.1
        let i := p.val.2.1
        let j := p.val.2.2
        let len : ℝ := ((j.val - i.val + 1 : ℕ) : ℝ)
        |(Finset.Icc i j).sum (fun l => X n k l w)| / Real.sqrt len - penalty (len / (n : ℝ))
      have hEq : D n = fun w => ⨆ p : I, score p w := by
        funext w
        change (if 0 < n then sSup _ else 0) = _
        rw [if_pos hn]
        apply congrArg sSup
        ext z
        change (∃ (k : Fin b) (i j : Fin (m n k)),
          i ≤ j ∧ d ≤ ((j.val - i.val + 1 : ℕ) : ℝ) / (m n k : ℝ) ∧
          z = |(Finset.Icc i j).sum (fun l => X n k l w)| /
            Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) -
              penalty (((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ))) ↔ ∃ p : I, score p w = z
        constructor
        · rintro ⟨k, i, j, hij, hlen, rfl⟩
          exact ⟨⟨⟨k, i, j⟩, hij, hlen⟩, rfl⟩
        · rintro ⟨⟨⟨k, i, j⟩, hij, hlen⟩, rfl⟩
          exact ⟨k, i, j, hij, hlen, rfl⟩
      rw [hEq]
      apply Measurable.iSup
      intro p
      apply Measurable.sub_const
      apply Measurable.div_const
      apply Measurable.abs
      exact Finset.measurable_sum _ (fun l _ => hXMeas n hn p.val.1 l)
    · simpa only [D, if_neg hn] using (measurable_const (a := (0 : ℝ)) :
        Measurable (fun _ : OmegaData => (0 : ℝ)))
  have hm (k : Fin b) : Tendsto (fun n => m n k) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    have hhalf : L k / 2 < L k := by linarith [hLPos k]
    obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / (L k / 2))
    filter_upwards [(hRatio k).eventually (lt_mem_nhds hhalf), eventually_ge_atTop M,
      eventually_ge_atTop (1 : ℕ)] with n hn hMn hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hMn' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
    have hhalfPos : 0 < L k / 2 := by linarith [hLPos k]
    have hNn := (div_lt_iff₀ hhalfPos).mp (lt_of_lt_of_le hM hMn')
    have hnm := (lt_div_iff₀ hnpos).mp hn
    exact_mod_cast (show (N : ℝ) ≤ (m n k : ℝ) by nlinarith only [hNn, hnm])
  have hThird (k : Fin b) : Integrable (fun x : ℝ => |x| ^ (3 : ℕ)) (F k : Measure ℝ) := by
    apply ((hFourth k).add (integrable_const (1 : ℝ))).mono'
      ((measurable_id.abs.pow_const 3).aestronglyMeasurable)
    filter_upwards with x
    change ‖|x| ^ (3 : ℕ)‖ ≤ |x| ^ (4 : ℕ) + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |x| ^ (3 : ℕ))]
    by_cases hx : |x| ≤ 1
    · have hh : |x| ^ (3 : ℕ) ≤ (1 : ℝ) ^ (3 : ℕ) := by gcongr <;> positivity
      norm_num at hh
      linarith [pow_nonneg (abs_nonneg x) 4]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (pow_nonneg (abs_nonneg x) 3)
      simp only [mul_one, ← pow_succ] at hh
      change |x| ^ (3 : ℕ) ≤ |x| ^ (4 : ℕ) at hh
      linarith
  let Z : ℕ → Fin b → ℕ → OmegaData → ℝ := fun n k l w =>
    if m n k = 0 then 0 else (Real.sqrt (m n k : ℝ))⁻¹ *
      (∑ i : Fin (m n k), if i.val < l then X n k i w else 0)
  let r : ℕ → Fin b → ℕ → ℕ → ℕ := fun n k q j => m n k * j / q
  let E : ℕ → ℕ → ℝ → Set OmegaData := fun n q eps =>
    {w | ∃ (k : Fin b) (j : Fin q) (l : ℕ), r n k q j.val ≤ l ∧
      l ≤ r n k q (j.val + 1) ∧ eps < |Z n k l w - Z n k (r n k q j.val) w|}
  obtain ⟨C, hC, hCF⟩ : ∃ C : ℝ, 3 ≤ C ∧
      ∀ k : Fin b, (∫ x : ℝ, |x| ^ (4 : ℕ) ∂(F k : Measure ℝ)) ≤ C := by
    haveI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin b))
      (fun k => ∫ x : ℝ, |x| ^ (4 : ℕ) ∂(F k : Measure ℝ)) Finset.univ_nonempty
    exact ⟨max 3 (∫ x : ℝ, |x| ^ (4 : ℕ) ∂(F k : Measure ℝ)), le_max_left _ _,
      fun j => (hk j (Finset.mem_univ j)).trans (le_max_right _ _)⟩
  have hcell := (rounded_partial_sum_cell_bound_9844a7e1 P b hb m hm X hXMeas
    hXIndep F hXLaw hMean hSecond hFourth).2 C hC hCF
  have hFloor (n : ℕ) (k : Fin b) (q j : ℕ) :
      ⌊(m n k : ℝ) * ((j : ℝ) / (q : ℝ))⌋₊ = r n k q j := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_natCast, Nat.floor_natCast]
  let m' : ℕ → Fin b → ℕ := fun n k => if 0 < n then m n k else 0
  let X' (n : ℕ) (k : Fin b) (i : Fin (m' n k)) : OmegaData → ℝ :=
    if hn : 0 < n then X n k ⟨i.val, by simpa only [m', if_pos hn] using i.isLt⟩ else 0
  have hm' (k : Fin b) : Tendsto (fun n => m' n k) atTop atTop := by
    apply (hm k).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [m', show 0 < n by omega]
  have hXMeas' (n : ℕ) (k : Fin b) (i : Fin (m' n k)) : Measurable (X' n k i) := by
    dsimp [X']
    split
    · exact hXMeas n ‹0 < n› k _
    · exact measurable_const
  have hXLaw' (n : ℕ) (k : Fin b) (i : Fin (m' n k)) :
      Measure.map (X' n k i) (P : Measure OmegaData) = (F k : Measure ℝ) := by
    dsimp [X']
    split
    · exact hXLaw n ‹0 < n› k _
    · have hi := i.isLt
      simp [m', ‹¬ 0 < n›] at hi
  let u (q : ℕ) (j : Fin (q + 1)) : ℝ := (j.val : ℝ) / (q : ℝ)
  have huZero (q : ℕ) : u q 0 = 0 := by simp [u]
  have huOne (q : ℕ) (hq : 0 < q) : u q (Fin.last q) = 1 := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    simp [u, hq']
  have huStrict (q : ℕ) (hq : 0 < q) : StrictMono (u q) := by
    intro i j hij
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    exact (div_lt_div_iff_of_pos_right hq').2 (by exact_mod_cast (show i.val < j.val from hij))
  have hXIndep' (n : ℕ) : iIndepFun
      (fun j : Sigma (fun k : Fin b => Fin (m' n k)) => X' n j.1 j.2)
      (P : Measure OmegaData) := by
    by_cases hn : 0 < n
    · let f : Sigma (fun k : Fin b => Fin (m' n k)) →
          Sigma (fun k : Fin b => Fin (m n k)) := fun j =>
        ⟨j.1, ⟨j.2.val, by simpa only [m', if_pos hn] using j.2.isLt⟩⟩
      have hf : Function.Injective f := by
        rintro ⟨k, i⟩ ⟨l, j⟩ h
        have hkl : k = l := congrArg Sigma.fst h
        subst l
        have hv : i.val = j.val := congrArg (fun p => p.2.val) h
        have hij : i = j := Fin.ext hv
        subst j
        rfl
      simpa only [f, X', dif_pos hn] using (hXIndep n hn).precomp hf
    · haveI : IsEmpty (Sigma (fun k : Fin b => Fin (m' n k))) := ⟨fun i => by
        have hi := i.2.isLt
        simp [m', hn] at hi⟩
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro A sets hsets
      have hA : A = ∅ := by ext i; exact isEmptyElim i
      subst A
      simp
  let Inc' (q n : ℕ) (w : OmegaData) (g : Sigma (fun _ : Fin b => Fin q)) : ℝ :=
    (∑ i : Fin (m' n g.1), if ⌊(m' n g.1 : ℝ) * u q g.2.castSucc⌋₊ ≤ i.val ∧
        i.val < ⌊(m' n g.1 : ℝ) * u q g.2.succ⌋₊ then X' n g.1 i w else 0) /
      Real.sqrt (m' n g.1 : ℝ)
  have hIncM (q n : ℕ) : Measurable (Inc' q n) := by
    apply measurable_pi_lambda
    intro g
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i hi
    split
    · exact hXMeas' n g.1 i
    · exact measurable_const
  let G (q : ℕ) (g : Sigma (fun _ : Fin b => Fin q)) : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 (u q g.2.succ - u q g.2.castSucc).toNNReal, inferInstance⟩
  have hIncCLT (q : ℕ) (hq : 0 < q) :
      Tendsto (fun n => P.map (hIncM q n).aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.pi (G q))) := by
    exact joint_block_grid_clt_03eea8d6 P b (by omega) m' X' hXMeas' hXIndep' F
      hXLaw' hMean hSecond hThird hm' (fun _ => q) (fun _ => hq) (fun _ => u q)
      (fun _ => huZero q) (fun _ => huOne q hq) (fun _ => huStrict q hq)
  let W (k : Fin b) (t : ℝ≥0) (w : OmegaB) : ℝ :=
    (B ((a k.castSucc).toNNReal + (L k).toNNReal * t) w - B (a k.castSucc).toNNReal w) /
      Real.sqrt ((L k).toNNReal : ℝ)
  let Rat01 := ↥(Set.Icc (0 : ℚ) 1)
  let V (k : Fin b) (w : OmegaB) (t : Rat01) : ℝ := W k ((t.val : ℝ)).toNNReal w
  have hBW : (∀ k, T21StandardBrownian (Q : Measure OmegaB) (W k)) ∧
      iIndepFun V (Q : Measure OmegaB) := by
    have h := brownian_rational_blocks_5dadccb4 Q B hB b hb a haZero haLast haStrict
    exact ⟨h.1, h.2.1⟩
  let J (q : ℕ) (w : OmegaB) (g : Sigma (fun _ : Fin b => Fin q)) : ℝ :=
    W g.1 (u q g.2.succ).toNNReal w - W g.1 (u q g.2.castSucc).toNNReal w
  have hJM (q : ℕ) : Measurable (J q) := by
    apply measurable_pi_lambda
    intro g
    exact ((hBW.1 g.1).measurable_eval _).sub ((hBW.1 g.1).measurable_eval _)
  have hU0 (q : ℕ) (j : Fin (q + 1)) : 0 ≤ u q j := by dsimp [u]; positivity
  have hU1 (q : ℕ) (hq : 0 < q) (j : Fin (q + 1)) : u q j ≤ 1 := by
    rw [← huOne q hq]
    exact (huStrict q hq).monotone (Fin.le_last j)
  have hJLaw (q : ℕ) (hq : 0 < q) (g : Sigma (fun _ : Fin b => Fin q)) :
      Measure.map (fun w => J q w g) (Q : Measure OmegaB) = (G q g : Measure ℝ) := by
    have htt := huStrict q hq (Fin.castSucc_lt_succ (i := g.2))
    have hnn : (u q g.2.castSucc).toNNReal < (u q g.2.succ).toNNReal := by
      exact_mod_cast (show ((u q g.2.castSucc).toNNReal : ℝ) <
        ((u q g.2.succ).toNNReal : ℝ) by
          simpa only [Real.toNNReal_of_nonneg (hU0 q _)] using htt)
    change Measure.map (fun w => W g.1 (u q g.2.succ).toNNReal w -
        W g.1 (u q g.2.castSucc).toNNReal w) (Q : Measure OmegaB) = _
    rw [(hBW.1 g.1).increment_law _ _ hnn]
    change gaussianReal 0 ((u q g.2.succ).toNNReal - (u q g.2.castSucc).toNNReal) =
      gaussianReal 0 (u q g.2.succ - u q g.2.castSucc).toNNReal
    have he : (u q g.2.succ).toNNReal - (u q g.2.castSucc).toNNReal =
        (u q g.2.succ - u q g.2.castSucc).toNNReal := by
      apply Subtype.ext
      change (((u q g.2.succ).toNNReal - (u q g.2.castSucc).toNNReal : ℝ≥0) : ℝ) =
        ((u q g.2.succ - u q g.2.castSucc).toNNReal : ℝ)
      rw [NNReal.coe_sub hnn.le, Real.toNNReal_of_nonneg (hU0 q g.2.succ),
        Real.toNNReal_of_nonneg (hU0 q g.2.castSucc),
        Real.toNNReal_of_nonneg (show 0 ≤ u q g.2.succ - u q g.2.castSucc from sub_nonneg.mpr htt.le)]
      rfl
    rw [he]
  have hJJoint (q : ℕ) (hq : 0 < q) :
      Q.map (hJM q).aemeasurable = ProbabilityMeasure.pi (G q) := by
    let H (k : Fin b) (w : OmegaB) (j : Fin q) := J q w ⟨k, j⟩
    let t (j : Fin (q + 1)) : Rat01 := ⟨(j.val : ℚ) / (q : ℚ), by
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      constructor
      · positivity
      · apply (div_le_iff₀ hq').2
        simp only [one_mul]
        exact_mod_cast (show j.val ≤ q by omega)⟩
    have ht (j : Fin (q + 1)) : ((t j).val : ℝ) = u q j := by
      simp [t, u, Rat.cast_div]
    have hH : iIndepFun H (Q : Measure OmegaB) := by
      let f (_ : Fin b) (v : Rat01 → ℝ) (j : Fin q) := v (t j.succ) - v (t j.castSucc)
      have hf (k : Fin b) : Measurable (f k) := by
        apply measurable_pi_lambda
        intro j
        exact (measurable_pi_apply _).sub (measurable_pi_apply _)
      simpa only [H, J, f, Function.comp_def, V, ht] using hBW.2.comp f hf
    have hHk (k : Fin b) : iIndepFun (fun (j : Fin q) w => H k w j) (Q : Measure OmegaB) := by
      apply (hBW.1 k).independent_increments q (fun j => (u q j).toNNReal)
      intro i j hij
      exact_mod_cast (show ((u q i).toNNReal : ℝ) < ((u q j).toNNReal : ℝ) by
        rw [Real.toNNReal_of_nonneg (hU0 q i), Real.toNNReal_of_nonneg (hU0 q j)]
        exact huStrict q hq hij)
    have hHmeas (k : Fin b) (j : Fin q) : Measurable (fun w => H k w j) := by
      change Measurable ((fun f : (Sigma (fun _ : Fin b => Fin q)) → ℝ => f ⟨k, j⟩) ∘ J q)
      exact (measurable_pi_apply (⟨k, j⟩ : Sigma (fun _ : Fin b => Fin q))).comp (hJM q)
    have hHmap (k : Fin b) : Measure.map (H k) (Q : Measure OmegaB) =
        Measure.pi (fun j : Fin q => (G q ⟨k, j⟩ : Measure ℝ)) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hHmeas k j).aemeasurable)).1 (hHk k)]
      congr 1
      funext j
      exact hJLaw q hq ⟨k, j⟩
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (hJM q) (MeasurableSet.univ_pi hs), Fintype.prod_sigma]
    let T (k : Fin b) := Set.univ.pi (fun j : Fin q => s ⟨k, j⟩)
    have hT (k : Fin b) : MeasurableSet (T k) := MeasurableSet.univ_pi (fun j => hs ⟨k, j⟩)
    have hEq : J q ⁻¹' Set.univ.pi s = ⋂ k ∈ (Finset.univ : Finset (Fin b)), H k ⁻¹' T k := by
      ext w
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter,
        Finset.mem_univ, T, H]
      exact ⟨fun hw k j => hw ⟨k, j⟩, fun hw g => hw g.1 g.2⟩
    rw [hEq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hH) Finset.univ
      (fun k _ => hT k)]
    apply Finset.prod_congr rfl
    intro k hk
    rw [← Measure.map_apply (measurable_pi_lambda _ (hHmeas k)) (hT k), hHmap k]
    exact Measure.pi_pi _ _
  let Prefix (q : ℕ) (v : (Sigma (fun _ : Fin b => Fin q)) → ℝ) (k : Fin b) (l : ℕ) : ℝ :=
    ∑ j ∈ Finset.range l, if hj : j < q then v ⟨k, ⟨j, hj⟩⟩ else 0
  have hPrefixC (q : ℕ) (k : Fin b) (l : ℕ) : Continuous (fun v => Prefix q v k l) := by
    induction l with
    | zero =>
      change Continuous (fun _ : (Sigma (fun _ : Fin b => Fin q)) → ℝ => (0 : ℝ))
      exact continuous_const
    | succ l ih =>
      simp only [Prefix, Finset.sum_range_succ] at ⊢
      change Continuous (fun v => Prefix q v k l + (if hj : l < q then v ⟨k, ⟨l, hj⟩⟩ else 0))
      by_cases hl : l < q
      · simp only [dif_pos hl]
        exact ih.add (continuous_apply (⟨k, ⟨l, hl⟩⟩ : Sigma (fun _ : Fin b => Fin q)))
      · simp only [dif_neg hl, add_zero]
        exact ih
  have hPrefixStep (q : ℕ) (v : (Sigma (fun _ : Fin b => Fin q)) → ℝ) (k : Fin b)
      (j : ℕ) (hj : j < q) : Prefix q v k (j + 1) = Prefix q v k j + v ⟨k, ⟨j, hj⟩⟩ := by
    simp only [Prefix, Finset.sum_range_succ, dif_pos hj]
  have hPrefixJ (q : ℕ) (w : OmegaB) (k : Fin b) (j : Fin (q + 1)) :
      Prefix q (J q w) k j.val = W k (u q j).toNNReal w - W k 0 w := by
    have hh : ∀ l : ℕ, ∀ hl : l < q + 1,
        Prefix q (J q w) k l = W k (u q ⟨l, hl⟩).toNNReal w - W k 0 w := by
      intro l
      induction l with
      | zero =>
        intro hl
        have hz : u q ⟨0, hl⟩ = 0 := huZero q
        change (0 : ℝ) = W k (u q ⟨0, hl⟩).toNNReal w - W k 0 w
        rw [hz]
        simp
      | succ l ih =>
        intro hl
        have hl' : l < q := by omega
        rw [hPrefixStep q (J q w) k l hl', ih (by omega)]
        change W k (u q ⟨l, by omega⟩).toNNReal w - W k 0 w +
          (W k (u q ⟨l + 1, hl⟩).toNNReal w - W k (u q ⟨l, by omega⟩).toNNReal w) = _
        ring
    exact hh j.val j.isLt
  have hrMono (n : ℕ) (k : Fin b) (q : ℕ) : Monotone (r n k q) := by
    intro i j hij
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)
  have hrZero (n : ℕ) (k : Fin b) (q : ℕ) : r n k q 0 = 0 := by simp [r]
  have hrLast (n : ℕ) (k : Fin b) (q : ℕ) (hq : 0 < q) : r n k q q = m n k := by
    change m n k * q / q = m n k
    rw [Nat.mul_comm, Nat.mul_div_cancel_left _ hq]
  have hPrefixDiff (n : ℕ) (k : Fin b) (l l' : ℕ) (hl : l ≤ l') (w : OmegaData) :
      Z n k l' w - Z n k l w =
        (∑ i : Fin (m n k), if l ≤ i.val ∧ i.val < l' then X n k i w else 0) /
          Real.sqrt (m n k : ℝ) := by
    by_cases hm0 : m n k = 0
    · simp [Z, hm0]
    · simp only [Z, if_neg hm0, ← mul_sub, div_eq_mul_inv]
      rw [mul_comm, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < l
      · rw [if_pos (lt_of_lt_of_le hi hl), if_pos hi, if_neg (fun hh => (not_le_of_gt hi) hh.1), sub_self]
      · by_cases hi' : i.val < l'
        · simp [hi, hi', le_of_not_gt hi]
        · simp [hi, hi']
  have hIncZ (n q : ℕ) (hn : 0 < n) (w : OmegaData)
      (g : Sigma (fun _ : Fin b => Fin q)) :
      Inc' q n w g = Z n g.1 (r n g.1 q (g.2.val + 1)) w - Z n g.1 (r n g.1 q g.2.val) w := by
    rw [hPrefixDiff n g.1 _ _ (hrMono n g.1 q (by omega))]
    have hme : m' n g.1 = m n g.1 := by simp [m', hn]
    let e : Fin (m' n g.1) ≃ Fin (m n g.1) :=
      ⟨Fin.cast hme, Fin.cast hme.symm, fun i => Fin.ext rfl, fun i => Fin.ext rfl⟩
    have he (i : Fin (m' n g.1)) : (e i).val = i.val := rfl
    have hF₁ : ⌊(m' n g.1 : ℝ) * u q g.2.castSucc⌋₊ = r n g.1 q g.2.val := by
      rw [hme]
      exact hFloor n g.1 q g.2.val
    have hF₂ : ⌊(m' n g.1 : ℝ) * u q g.2.succ⌋₊ = r n g.1 q (g.2.val + 1) := by
      rw [hme]
      exact hFloor n g.1 q (g.2.val + 1)
    dsimp only [Inc']
    rw [hF₁, hF₂]
    have hDen : Real.sqrt (m' n g.1 : ℝ) = Real.sqrt (m n g.1 : ℝ) := by rw [hme]
    rw [hDen]
    congr 1
    rw [← Equiv.sum_comp e (fun i => if r n g.1 q g.2.val ≤ i.val ∧
      i.val < r n g.1 q (g.2.val + 1) then X n g.1 i w else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [he, X', dif_pos hn]
    rfl
  have hPrefixData (n q : ℕ) (hn : 0 < n) (w : OmegaData) (k : Fin b) (j : Fin (q + 1)) :
      Prefix q (Inc' q n w) k j.val = Z n k (r n k q j.val) w := by
    have hh : ∀ l : ℕ, l < q + 1 → Prefix q (Inc' q n w) k l = Z n k (r n k q l) w := by
      intro l
      induction l with
      | zero =>
        intro _
        simp [Prefix, hrZero, Z]
      | succ l ih =>
        intro hl
        have hl' : l < q := by omega
        rw [hPrefixStep q (Inc' q n w) k l hl', ih (by omega), hIncZ n q hn w ⟨k, ⟨l, hl'⟩⟩]
        change Z n k (r n k q l) w + (Z n k (r n k q (l + 1)) w - Z n k (r n k q l) w) = _
        ring
    exact hh j.val j.isLt
  let Iq (q : ℕ) := {p : Fin b × Fin (q + 1) × Fin (q + 1) //
    d ≤ u q p.2.2 - u q p.2.1}
  have hIq (q : ℕ) (hq : 0 < q) : (Finset.univ : Finset (Iq q)).Nonempty := by
    let k : Fin b := ⟨0, by omega⟩
    have hp : d ≤ u q (Fin.last q) - u q 0 := by rw [huOne q hq, huZero q, sub_zero]; exact hdLt.le
    exact ⟨⟨(k, 0, Fin.last q), hp⟩, Finset.mem_univ _⟩
  let fGrid (q : ℕ) (p : Iq q) (v : (Sigma (fun _ : Fin b => Fin q)) → ℝ) : ℝ :=
    let k := p.val.1
    let i := p.val.2.1
    let j := p.val.2.2
    let z := u q j - u q i
    |Prefix q v k j.val - Prefix q v k i.val| / Real.sqrt z - penalty (L k * z)
  let Grid (q : ℕ) (hq : 0 < q) (v : (Sigma (fun _ : Fin b => Fin q)) → ℝ) : ℝ :=
    Finset.univ.sup' (hIq q hq) (fun p => fGrid q p v)
  have hGridC (q : ℕ) (hq : 0 < q) : Continuous (Grid q hq) := by
    have hp (p : Iq q) : Continuous (fGrid q p) := by
      change Continuous (fun v => |Prefix q v p.val.1 p.val.2.2.val -
        Prefix q v p.val.1 p.val.2.1.val| / Real.sqrt (u q p.val.2.2 - u q p.val.2.1) -
        penalty (L p.val.1 * (u q p.val.2.2 - u q p.val.2.1)))
      exact (((hPrefixC q _ _).sub (hPrefixC q _ _)).abs.div_const _).sub continuous_const
    have h := Continuous.finset_sup' (hIq q hq) (fun p _ => hp p)
    have he : Grid q hq = (Finset.univ : Finset (Iq q)).sup' (hIq q hq) (fGrid q) := by
      funext v
      apply le_antisymm
      · apply Finset.sup'_le
        intro p hp'
        exact (Finset.le_sup' (fGrid q) hp') v
      · have hh : (Finset.univ : Finset (Iq q)).sup' (hIq q hq) (fGrid q) ≤
            fun v => Grid q hq v := by
          apply Finset.sup'_le
          intro p hp'
          intro x
          exact Finset.le_sup' (fun i => fGrid q i x) hp'
        exact hh v
    rw [he]
    exact h
  let DG (q : ℕ) (hq : 0 < q) (n : ℕ) := Grid q hq ∘ Inc' q n
  let SG (q : ℕ) (hq : 0 < q) := Grid q hq ∘ J q
  have hDGM (q : ℕ) (hq : 0 < q) (n : ℕ) : Measurable (DG q hq n) :=
    (hGridC q hq).measurable.comp (hIncM q n)
  have hSGM (q : ℕ) (hq : 0 < q) : Measurable (SG q hq) :=
    (hGridC q hq).measurable.comp (hJM q)
  have hGridCLT (q : ℕ) (hq : 0 < q) :
      Tendsto (fun n => P.map (hDGM q hq n).aemeasurable) atTop (𝓝 (Q.map (hSGM q hq).aemeasurable)) := by
    have h := (ProbabilityMeasure.continuous_map (hGridC q hq)).continuousAt.tendsto.comp (hIncCLT q hq)
    rw [← hJJoint q hq] at h
    have hP (n : ℕ) : (P.map (hIncM q n).aemeasurable).map (hGridC q hq).measurable.aemeasurable =
        P.map (hDGM q hq n).aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (hGridC q hq).measurable (hIncM q n)]
      rfl
    have hQ : (Q.map (hJM q).aemeasurable).map (hGridC q hq).measurable.aemeasurable =
        Q.map (hSGM q hq).aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (hGridC q hq).measurable (hJM q)]
      rfl
    simpa only [Function.comp_def, hP, hQ] using h
  let time (k : Fin b) (x : ℝ) : ℝ := a k.castSucc + L k * x
  let HScore (k : Fin b) (w : OmegaB) (s t : ℝ) : ℝ :=
    |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - penalty (t - s)
  let HS (k : Fin b) (w : OmegaB) : Set ℝ := {z | ∃ s t : ℝ,
    a k.castSucc ≤ s ∧ s < t ∧ t ≤ a k.succ ∧ d * L k ≤ t - s ∧ z = HScore k w s t}
  have hSB : ∀ᵐ w ∂(Q : Measure OmegaB), ∀ k,
      (HS k w).Nonempty ∧ BddAbove (HS k w) ∧
      (sSup ((fun z : ℝ => (z : EReal)) '' HS k w)).toReal = sSup (HS k w) := by
    rw [ae_all_iff]
    intro k
    have h := ((brownian_scan_representation_a4b2f0a8 Q B hB (a k.castSucc) (a k.succ)
      (haNonneg k.castSucc) (haStep k) (haLeOne k.succ)).2.2.2.2.1 d hdPos hdLt).2.2.2
    filter_upwards [h] with w hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  have htimeNN (k : Fin b) (x : ℝ) (hx : 0 ≤ x) :
      (time k x).toNNReal = (a k.castSucc).toNNReal + (L k).toNNReal * x.toNNReal := by
    have ht : 0 ≤ time k x := add_nonneg (haNonneg _) (mul_nonneg (hLPos k).le hx)
    apply Subtype.ext
    change ((time k x).toNNReal : ℝ) =
      (((a k.castSucc).toNNReal + (L k).toNNReal * x.toNNReal : ℝ≥0) : ℝ)
    rw [NNReal.coe_add, NNReal.coe_mul, Real.toNNReal_of_nonneg ht,
      Real.toNNReal_of_nonneg (haNonneg k.castSucc), Real.toNNReal_of_nonneg (hLPos k).le,
      Real.toNNReal_of_nonneg hx]
    rfl
  have hScore (k : Fin b) (w : OmegaB) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
      HScore k w (time k x) (time k y) =
        |W k y.toNNReal w - W k x.toNNReal w| / Real.sqrt (y - x) - penalty (L k * (y - x)) := by
    have hdiff : time k y - time k x = L k * (y - x) := by dsimp [time]; ring
    have hsqrt : Real.sqrt (L k) ≠ 0 := (Real.sqrt_pos.mpr (hLPos k)).ne'
    have hW : W k y.toNNReal w - W k x.toNNReal w =
        (B (time k y).toNNReal w - B (time k x).toNNReal w) / Real.sqrt (L k) := by
      rw [htimeNN k x hx, htimeNN k y (hx.trans hxy.le)]
      dsimp only [W]
      rw [Real.toNNReal_of_nonneg (hLPos k).le]
      change (_ - _) / Real.sqrt (L k) - (_ - _) / Real.sqrt (L k) = _
      rw [← sub_div]
      congr 1
      ring
    dsimp only [HScore]
    rw [hdiff, hW, Real.sqrt_mul (hLPos k).le, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg (L k)), div_div]
  have hRound (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ∃ i j : Fin (q + 1), u q i ≤ x ∧ x ≤ u q j ∧
        x - u q i < 1 / (q : ℝ) ∧ u q j - x < 1 / (q : ℝ) := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg hq'.le hx.1
    have hqx' : (q : ℝ) * x ≤ q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hq'.le
    have hi : ⌊(q : ℝ) * x⌋₊ ≤ q := by
      exact_mod_cast (Nat.floor_le hqx).trans hqx'
    have hj : ⌈(q : ℝ) * x⌉₊ ≤ q := Nat.ceil_le.mpr hqx'
    refine ⟨⟨⌊(q : ℝ) * x⌋₊, by omega⟩, ⟨⌈(q : ℝ) * x⌉₊, by omega⟩, ?_, ?_, ?_, ?_⟩
    · exact (div_le_iff₀ hq').2 (by simpa only [mul_comm x (q : ℝ)] using Nat.floor_le hqx)
    · exact (le_div_iff₀ hq').2 (by simpa only [mul_comm x (q : ℝ)] using Nat.le_ceil ((q : ℝ) * x))
    · dsimp [u]
      rw [sub_div' hq'.ne']
      apply (div_lt_div_iff_of_pos_right hq').2
      linarith only [Nat.lt_floor_add_one ((q : ℝ) * x)]
    · dsimp [u]
      have he : (↑⌈(q : ℝ) * x⌉₊ : ℝ) / (q : ℝ) - x =
          ((↑⌈(q : ℝ) * x⌉₊ : ℝ) - (q : ℝ) * x) / (q : ℝ) := by field_simp
      rw [he]
      exact (div_lt_div_iff_of_pos_right hq').2 (by linarith only [Nat.ceil_lt_add_one hqx])
  have hGridScoreB (q : ℕ) (w : OmegaB) (p : Iq q) :
      fGrid q p (J q w) = HScore p.val.1 w (time p.val.1 (u q p.val.2.1))
        (time p.val.1 (u q p.val.2.2)) := by
    have hxy : u q p.val.2.1 < u q p.val.2.2 := by linarith [p.property]
    dsimp only [fGrid]
    rw [hPrefixJ, hPrefixJ, hScore _ _ _ _ (hU0 q _) hxy]
    ring_nf
  haveI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hSReal (w : OmegaB) (hw : ∀ k, (HS k w).Nonempty ∧ BddAbove (HS k w) ∧
      (sSup ((fun z : ℝ => (z : EReal)) '' HS k w)).toReal = sSup (HS k w)) :
      S w = ⨆ k, sSup (HS k w) := by
    change (⨆ k, (sSup ((fun z : ℝ => (z : EReal)) '' HS k w)).toReal) = _
    congr 1
    funext k
    exact (hw k).2.2
  have hGridLeS (q : ℕ) (hq : 0 < q) (w : OmegaB) (hw : ∀ k,
      (HS k w).Nonempty ∧ BddAbove (HS k w) ∧
      (sSup ((fun z : ℝ => (z : EReal)) '' HS k w)).toReal = sSup (HS k w)) :
      SG q hq w ≤ S w := by
    change Grid q hq (J q w) ≤ S w
    rw [hSReal w hw]
    apply Finset.sup'_le
    intro p _
    rw [hGridScoreB]
    apply le_trans _ (le_ciSup (Set.finite_range (fun k => sSup (HS k w))).bddAbove p.val.1)
    apply le_csSup (hw p.val.1).2.1
    refine ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp [time]
      linarith [mul_nonneg (hLPos p.val.1).le (hU0 q p.val.2.1)]
    · dsimp [time]
      have hxy : u q p.val.2.1 < u q p.val.2.2 := by linarith [p.property]
      linarith [mul_lt_mul_of_pos_left hxy (hLPos p.val.1)]
    · dsimp [time, L]
      linarith [mul_le_mul_of_nonneg_left (hU1 q hq p.val.2.2) (hLPos p.val.1).le]
    · dsimp [time]
      linarith [mul_le_mul_of_nonneg_left p.property (hLPos p.val.1).le]
  have hPenaltyC (x : ℝ) (hx : 0 < x) : ContinuousAt penalty x := by
    have hdiv : ContinuousAt (fun y : ℝ => Real.exp 1 / y) x :=
      continuousAt_const.div continuous_id.continuousAt hx.ne'
    have hp := (Real.continuousAt_log (div_pos (Real.exp_pos _) hx).ne').comp hdiv
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hp)
  have hInvMesh : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      apply tendsto_atTop.2
      intro N
      filter_upwards [eventually_ge_atTop N] with n hn
      omega
    have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hNat
    simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht
  have hBrownGrid : ∀ᵐ w ∂(Q : Measure OmegaB),
      Tendsto (fun n : ℕ => SG (n + 1) (by omega) w) atTop (𝓝 (S w)) := by
    filter_upwards [hSB, hB.continuous_ae] with w hw hwc
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ k : Fin b, ∃ z ∈ HS k w, S w - ε / 2 < z := by
      by_contra! h
      have hle : S w ≤ S w - ε / 2 := by
        conv_lhs => rw [hSReal w hw]
        exact ciSup_le (fun k => csSup_le (hw k).1 (h k))
      linarith
    obtain ⟨k, z, ⟨s, t, hs, hst, ht, hcut, hz⟩, hnear⟩ := hex
    let x := (s - a k.castSucc) / L k
    let y := (t - a k.castSucc) / L k
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hs) (hLPos k).le
      · apply (div_le_iff₀ (hLPos k)).2
        dsimp [L]
        linarith
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr (hs.trans hst.le)) (hLPos k).le
      · apply (div_le_iff₀ (hLPos k)).2
        dsimp [L]
        linarith
    have hxs : time k x = s := by dsimp only [time, x]; field_simp [(hLPos k).ne']; ring
    have hyt : time k y = t := by dsimp only [time, y]; field_simp [(hLPos k).ne']; ring
    have hdxy : d ≤ y - x := by
      dsimp only [y, x]
      rw [← sub_div, le_div_iff₀ (hLPos k)]
      linarith only [hcut]
    have hrnd (n : ℕ) : ∃ i j : Fin (n + 1 + 1),
        u (n + 1) i ≤ x ∧ y ≤ u (n + 1) j ∧
        x - u (n + 1) i < 1 / ((n + 1 : ℕ) : ℝ) ∧
        u (n + 1) j - y < 1 / ((n + 1 : ℕ) : ℝ) := by
      obtain ⟨i, _, hi, _, hi', _⟩ := hRound (n + 1) (by omega) x hx
      obtain ⟨_, j, _, hj, _, hj'⟩ := hRound (n + 1) (by omega) y hy
      exact ⟨i, j, hi, hj, hi', hj'⟩
    choose i j hi hj hi' hj' using hrnd
    have hiT : Tendsto (fun n => u (n + 1) (i n)) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hInvMesh η hη
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hi n))]
      have hh := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
      linarith only [hh, hi' n]
    have hjT : Tendsto (fun n => u (n + 1) (j n)) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hInvMesh η hη
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hj n))]
      have hh := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
      linarith only [hh, hj' n]
    let s' (n : ℕ) := time k (u (n + 1) (i n))
    let t' (n : ℕ) := time k (u (n + 1) (j n))
    have htimeC : Continuous (time k) := by dsimp only [time]; fun_prop
    have hsT : Tendsto s' atTop (𝓝 s) := by
      simpa only [s', Function.comp_def, hxs] using htimeC.continuousAt.tendsto.comp hiT
    have htT : Tendsto t' atTop (𝓝 t) := by
      simpa only [t', Function.comp_def, hyt] using htimeC.continuousAt.tendsto.comp hjT
    have hF : Continuous (fun t : ℝ => B t.toNNReal w) := hwc.comp continuous_real_toNNReal
    have hdiff := htT.sub hsT
    have hnum := ((hF.continuousAt.tendsto.comp htT).sub (hF.continuousAt.tendsto.comp hsT)).abs
    have hden := hdiff.sqrt
    have hpen := (hPenaltyC (t - s) (sub_pos.mpr hst)).tendsto.comp hdiff
    have hscoreT : Tendsto (fun n => HScore k w (s' n) (t' n)) atTop (𝓝 z) := by
      rw [hz]
      exact (hnum.div hden (Real.sqrt_pos.mpr (sub_pos.mpr hst)).ne').sub hpen
    have hevent := hscoreT.eventually (lt_mem_nhds hnear)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    refine ⟨N, fun n hn => ?_⟩
    let p : Iq (n + 1) := ⟨(k, i n, j n), by linarith only [hi n, hj n, hdxy]⟩
    have hlow : HScore k w (s' n) (t' n) ≤ SG (n + 1) (by omega) w := by
      rw [show HScore k w (s' n) (t' n) = fGrid (n + 1) p (J (n + 1) w) from
        (hGridScoreB _ _ p).symm]
      exact Finset.le_sup' (fun p => fGrid (n + 1) p (J (n + 1) w)) (Finset.mem_univ p)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hGridLeS _ (by omega) w hw))]
    linarith only [hlow, hN n hn, hε]
  let ell (n : ℕ) (k : Fin b) : ℝ := (m n k : ℝ) / (n : ℝ)
  let len (n : ℕ) (k : Fin b) (i j : ℕ) : ℝ := ((j : ℝ) - (i : ℝ)) / (m n k : ℝ)
  let AScore (n : ℕ) (k : Fin b) (i j : ℕ) (w : OmegaData) : ℝ :=
    |Z n k j w - Z n k i w| / Real.sqrt (len n k i j) - penalty (ell n k * len n k i j)
  let AS (n : ℕ) (w : OmegaData) : Set ℝ :=
    {z | ∃ (k : Fin b) (i j : ℕ), i < j ∧ j ≤ m n k ∧ d ≤ len n k i j ∧ z = AScore n k i j w}
  have hAScore (n : ℕ) (k : Fin b) (i j : Fin (m n k)) (hij : i ≤ j) (w : OmegaData) :
      AScore n k i.val (j.val + 1) w =
        |(Finset.Icc i j).sum (fun l : Fin (m n k) => X n k l w)| /
          Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) -
          penalty (((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hm0 : (0 : ℝ) < m n k := by exact_mod_cast (show 0 < m n k by omega)
    have hv : i.val ≤ j.val := hij
    have hlen : ((j.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = ((j.val - i.val + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_sub hv, Nat.cast_one]
      ring
    have hs : (∑ l : Fin (m n k), if i.val ≤ l.val ∧ l.val < j.val + 1 then X n k l w else 0) =
        (Finset.Icc i j).sum (fun l => X n k l w) := by
      rw [← Finset.sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      change (i.val ≤ l.val ∧ l.val < j.val + 1) ↔ i.val ≤ l.val ∧ l.val ≤ j.val
      omega
    have hp : ell n k * len n k i.val (j.val + 1) = ((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [ell, len]
      rw [hlen]
      have he : (m n k : ℝ) / (n : ℝ) * (↑(j.val - i.val + 1) / (m n k : ℝ)) =
          ((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
        simp only [div_eq_mul_inv]
        calc
          _ = ((m n k : ℝ) * (m n k : ℝ)⁻¹) * (↑(j.val - i.val + 1) * (n : ℝ)⁻¹) := by ring
          _ = _ := by simp [hm0.ne']
      exact he
    dsimp only [AScore]
    rw [hPrefixDiff n k _ _ (by omega), hs, hp, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_div]
    have hM : (m n k : ℝ) * len n k i.val (j.val + 1) = ((j.val - i.val + 1 : ℕ) : ℝ) := by
      dsimp only [len]
      rw [hlen]
      field_simp
    rw [← Real.sqrt_mul hm0.le, hM]
  have hDRep (n : ℕ) (hn : 0 < n) (w : OmegaData) : D n w = sSup (AS n w) := by
    change (if 0 < n then sSup _ else 0) = _
    rw [if_pos hn]
    apply congrArg sSup
    ext z
    change (∃ (k : Fin b) (i j : Fin (m n k)), i ≤ j ∧
      d ≤ ((j.val - i.val + 1 : ℕ) : ℝ) / (m n k : ℝ) ∧
      z = |(Finset.Icc i j).sum (fun l => X n k l w)| /
        Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) -
        penalty (((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ))) ↔ z ∈ AS n w
    have hlen (k : Fin b) (i j : Fin (m n k)) (hij : i ≤ j) :
        len n k i.val (j.val + 1) = ((j.val - i.val + 1 : ℕ) : ℝ) / (m n k : ℝ) := by
      have hv : i.val ≤ j.val := hij
      dsimp only [len]
      simp only [Nat.cast_add, Nat.cast_sub hv, Nat.cast_one]
      congr 1
      ring
    constructor
    · rintro ⟨k, i, j, hij, hd, hz⟩
      have hv : i.val ≤ j.val := hij
      exact ⟨k, i.val, j.val + 1, by omega, by omega, (hlen k i j hij).symm ▸ hd,
        hz.trans (hAScore n k i j hij w).symm⟩
    · rintro ⟨k, i, j, hij, hmj, hd, hz⟩
      let i' : Fin (m n k) := ⟨i, by omega⟩
      let j' : Fin (m n k) := ⟨j - 1, by omega⟩
      have hij' : i' ≤ j' := by change i ≤ j - 1; omega
      have hj' : j'.val + 1 = j := by dsimp [j']; omega
      refine ⟨k, i', j', hij', ?_, ?_⟩
      · rw [← hlen k i' j' hij', hj']
        exact hd
      · rw [← hAScore n k i' j' hij' w, hj']
        exact hz
  have hCellPoint (n q : ℕ) (eps : ℝ) (w : OmegaData) (hw : w ∉ E n q eps)
      (k : Fin b) (j : Fin q) (l : ℕ) (hl : r n k q j.val ≤ l)
      (hl' : l ≤ r n k q (j.val + 1)) : |Z n k l w - Z n k (r n k q j.val) w| ≤ eps := by
    exact le_of_not_gt (fun h => hw ⟨k, j, l, hl, hl', h⟩)
  have hSampleToGrid (n q : ℕ) (hq : 0 < q) (eps : ℝ) (heps : 0 ≤ eps)
      (w : OmegaData) (hw : w ∉ E n q eps) (k : Fin b) (hmk : 0 < m n k)
      (l : ℕ) (hl : l ≤ m n k) :
      ∃ i j : Fin (q + 1),
        u q i ≤ (l : ℝ) / (m n k : ℝ) ∧ (l : ℝ) / (m n k : ℝ) ≤ u q j ∧
        (l : ℝ) / (m n k : ℝ) - u q i < 1 / (q : ℝ) ∧
        u q j - (l : ℝ) / (m n k : ℝ) < 1 / (q : ℝ) ∧
        |Z n k l w - Z n k (r n k q i.val) w| ≤ eps ∧
        |Z n k l w - Z n k (r n k q j.val) w| ≤ 2 * eps := by
    have hm' : 0 < (m n k : ℝ) := by exact_mod_cast hmk
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    let x : ℝ := (l : ℝ) / (m n k : ℝ)
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [x]; positivity, (div_le_iff₀ hm').2 ?_⟩
      rw [one_mul]
      exact_mod_cast hl
    obtain ⟨i, j, hi, hj, hi', hj'⟩ := hRound q hq x hx
    have hij : i ≤ j := (huStrict q hq).le_iff_le.mp (hi.trans hj)
    have hijd : (j.val : ℝ) - (i.val : ℝ) < 2 := by
      have htwo : 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / (q : ℝ) := by rw [← add_div]; norm_num
      have hh : u q j - u q i < 2 / (q : ℝ) := by rw [← htwo]; linarith only [hi', hj']
      dsimp only [u] at hh
      rw [← sub_div] at hh
      exact (div_lt_div_iff_of_pos_right hq').mp hh
    have hijd' : j.val < i.val + 2 := by exact_mod_cast (show (j.val : ℝ) < ((i.val + 2 : ℕ) : ℝ) by push_cast; linarith)
    have hir : r n k q i.val ≤ l := by
      rw [← hFloor n k q i.val]
      have h : (m n k : ℝ) * ((i.val : ℝ) / (q : ℝ)) ≤ (l : ℝ) := by
        simpa only [u, mul_comm] using (le_div_iff₀ hm').mp hi
      simpa only [Nat.floor_natCast] using Nat.floor_mono h
    have hjr : l ≤ r n k q j.val := by
      rw [← hFloor n k q j.val]
      apply Nat.le_floor
      have h := (div_le_iff₀ hm').mp hj
      simpa only [u, mul_comm] using h
    refine ⟨i, j, hi, hj, hi', hj', ?_⟩
    by_cases he : i.val = j.val
    · have hlr : l = r n k q i.val := by rw [← he] at hjr; omega
      rw [← he, ← hlr]
      simp only [sub_self, abs_zero]
      exact ⟨heps, by linarith⟩
    · have hej : j.val = i.val + 1 := by have hh : i.val ≤ j.val := hij; omega
      let I : Fin q := ⟨i.val, by have hh := j.isLt; omega⟩
      have h₁ := hCellPoint n q eps w hw k I l hir (by simpa only [I, ← hej] using hjr)
      have h₂ := hCellPoint n q eps w hw k I (r n k q j.val)
        (hrMono n k q (show i.val ≤ j.val from hij)) (by simp [I, ← hej])
      refine ⟨h₁, ?_⟩
      calc
        _ = |(Z n k l w - Z n k (r n k q i.val) w) -
              (Z n k (r n k q j.val) w - Z n k (r n k q i.val) w)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by dsimp [I] at h₁ h₂; linarith)
  have hGridToSample (n q : ℕ) (hq : 0 < q) (eps : ℝ) (heps : 0 ≤ eps)
      (w : OmegaData) (hw : w ∉ E n q eps) (k : Fin b) (hmk : q ≤ m n k)
      (j : Fin (q + 1)) :
      ∃ l l' : ℕ, l ≤ m n k ∧ l' ≤ m n k ∧
        (l : ℝ) / (m n k : ℝ) ≤ u q j ∧ u q j ≤ (l' : ℝ) / (m n k : ℝ) ∧
        u q j - (l : ℝ) / (m n k : ℝ) < 1 / (q : ℝ) ∧
        (l' : ℝ) / (m n k : ℝ) - u q j < 1 / (q : ℝ) ∧
        Z n k l w = Z n k (r n k q j.val) w ∧
        |Z n k l' w - Z n k (r n k q j.val) w| ≤ eps := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hmq : (q : ℝ) ≤ (m n k : ℝ) := by exact_mod_cast hmk
    have hm' := hq'.trans_le hmq
    let v : ℝ := (m n k : ℝ) * u q j
    have hv : 0 ≤ v := mul_nonneg hm'.le (hU0 q j)
    have hvM : v ≤ (m n k : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hU1 q hq j) hm'.le
    have hf : ⌊v⌋₊ = r n k q j.val := hFloor n k q j.val
    have hfc : ⌊v⌋₊ ≤ m n k := by exact_mod_cast (Nat.floor_le hv).trans hvM
    have hcc : ⌈v⌉₊ ≤ m n k := Nat.ceil_le.mpr hvM
    have hRecip : 1 / (m n k : ℝ) ≤ 1 / (q : ℝ) := by
      gcongr
    refine ⟨⌊v⌋₊, ⌈v⌉₊, hfc, hcc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (div_le_iff₀ hm').2 (by simpa only [v, mul_comm] using Nat.floor_le hv)
    · exact (le_div_iff₀ hm').2 (by simpa only [v, mul_comm] using Nat.le_ceil v)
    · apply lt_of_lt_of_le _ hRecip
      rw [sub_div' hm'.ne']
      apply (div_lt_div_iff_of_pos_right hm').2
      dsimp only [v] at *
      linarith only [Nat.lt_floor_add_one ((m n k : ℝ) * u q j)]
    · apply lt_of_lt_of_le _ hRecip
      have he : (↑⌈v⌉₊ : ℝ) / (m n k : ℝ) - u q j =
          ((↑⌈v⌉₊ : ℝ) - v) / (m n k : ℝ) := by dsimp only [v]; field_simp
      rw [he]
      exact (div_lt_div_iff_of_pos_right hm').2 (by linarith only [Nat.ceil_lt_add_one hv])
    · rw [hf]
    · by_cases hj : j.val < q
      · let I : Fin q := ⟨j.val, hj⟩
        have hnext : (m n k : ℝ) * u q I.succ = v + (m n k : ℝ) / (q : ℝ) := by
          dsimp only [v, u, I]
          change (m n k : ℝ) * ((↑(j.val + 1 : ℕ) : ℝ) / (q : ℝ)) = _
          push_cast
          ring
        have hceil : ⌈v⌉₊ ≤ r n k q (j.val + 1) := by
          rw [← hFloor n k q (j.val + 1)]
          apply Nat.le_floor
          change (↑⌈v⌉₊ : ℝ) ≤ (m n k : ℝ) * u q I.succ
          rw [hnext]
          have hfrac : 1 ≤ (m n k : ℝ) / (q : ℝ) := by
            apply (le_div_iff₀ hq').2
            simpa only [one_mul] using hmq
          linarith only [Nat.ceil_lt_add_one hv, hfrac]
        have hfloor : r n k q j.val ≤ ⌈v⌉₊ := by
          rw [← hf]
          exact_mod_cast (Nat.floor_le hv).trans (Nat.le_ceil v)
        exact hCellPoint n q eps w hw k I _ hfloor hceil
      · have hj' : j = Fin.last q := Fin.ext (by have hh := j.isLt; exact show j.val = q by omega)
        subst j
        have hv' : v = (m n k : ℝ) := by dsimp only [v]; rw [huOne q hq, mul_one]
        rw [show ⌈v⌉₊ = m n k by rw [hv']; simp, show (Fin.last q).val = q from rfl, hrLast n k q hq]
        simpa only [sub_self, abs_zero] using heps
  have hASFinite (n : ℕ) (w : OmegaData) : (AS n w).Finite := by
    let f (p : Sigma (fun k : Fin b => Fin (m n k + 1) × Fin (m n k + 1))) :=
      AScore n p.1 p.2.1.val p.2.2.val w
    apply (Set.finite_range f).subset
    rintro z ⟨k, i, j, hij, hj, _, rfl⟩
    exact ⟨⟨k, ⟨i, by omega⟩, ⟨j, by omega⟩⟩, rfl⟩
  have hASNonempty (n : ℕ) (hmn : ∀ k, 0 < m n k) (w : OmegaData) : (AS n w).Nonempty := by
    let k : Fin b := ⟨0, by omega⟩
    have hmk : (0 : ℝ) < m n k := by exact_mod_cast hmn k
    refine ⟨_, k, 0, m n k, hmn k, le_rfl, ?_, rfl⟩
    simpa [len, hmk.ne'] using hdLt.le
  have hRho (n : ℕ) (k : Fin b) (hn : 0 < n) : ell n k ≤ 1 := by
    have hmn : m n k ≤ n := by
      calc
        m n k ≤ ∑ j, m n j := Finset.single_le_sum (f := m n) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
        _ = n := hRowSize n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    simpa only [one_mul] using (show (m n k : ℝ) ≤ n by exact_mod_cast hmn)
  have hLlower : ∃ c : ℝ, 0 < c ∧ ∀ k, 2 * c ≤ L k := by
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin b))
      (fun k => -(L k)) Finset.univ_nonempty
    refine ⟨L k / 2, by linarith [hLPos k], fun j => ?_⟩
    linarith only [hk j (Finset.mem_univ j)]
  obtain ⟨c, hc, hcL⟩ := hLlower
  have hEll : ∀ᶠ n : ℕ in atTop, ∀ k, ell n k ∈ Set.Icc c 1 := by
    rw [eventually_all]
    intro k
    have hk : c < L k := by linarith [hcL k]
    filter_upwards [(hRatio k).eventually (lt_mem_nhds hk), eventually_ge_atTop (1 : ℕ)] with n hn hn'
    exact ⟨hn.le, hRho n k (by omega)⟩
  have hEllError (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ k, |ell n k - L k| < η := by
    rw [eventually_all]
    intro k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hRatio k) η hη
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq, ell, L] using hN n hn
  have hCellSmall (eps delta : ℝ) (heps : 0 < eps) (hdelta : 0 < delta) :
      ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀, ∀ᶠ n : ℕ in atTop,
        (P : Measure OmegaData) (E n q eps) ≤ ENNReal.ofReal delta := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C * (b : ℝ) / (delta * eps ^ (4 : ℕ)))
    let q₀ := N + 1
    have hq₀ : 1 ≤ q₀ := by dsimp [q₀]; omega
    refine ⟨q₀, hq₀, hcell.2 eps delta heps hdelta q₀ hq₀ ?_⟩
    have hdε : 0 < delta * eps ^ (4 : ℕ) := by positivity
    have hq' : 0 < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
    have hlt := (div_lt_iff₀ hdε).mp hN
    have hNq : (N : ℝ) ≤ q₀ := by exact_mod_cast (show N ≤ q₀ by dsimp [q₀]; omega)
    have h := mul_le_mul_of_nonneg_right hNq hdε.le
    apply (div_le_iff₀ (mul_pos hq' (pow_pos heps 4))).2
    nlinarith only [hlt, h]
  let BadNorm (n : ℕ) (M : ℝ) : Set OmegaData :=
    {w | ∃ (k : Fin b) (l : ℕ), l ≤ m n k ∧ M < |Z n k l w|}
  have hTight (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, (P : Measure OmegaData) (BadNorm n M) ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
    obtain ⟨q, hq, hqSmall⟩ := hCellSmall 1 (δ / 2) (by norm_num) (by positivity)
    let Bad (R : ℕ) : Set ((Sigma (fun _ : Fin b => Fin q)) → ℝ) :=
      {v | ∃ (k : Fin b) (i : Fin (q + 1)), (R : ℝ) ≤ |Prefix q v k i.val|}
    have hClosed (R : ℕ) : IsClosed (Bad R) := by
      have he : Bad R = ⋃ (k : Fin b) (i : Fin (q + 1)),
          {v | (R : ℝ) ≤ |Prefix q v k i.val|} := by ext v; simp [Bad]
      rw [he]
      exact isClosed_iUnion_of_finite (fun k => isClosed_iUnion_of_finite (fun i =>
        isClosed_le continuous_const (hPrefixC q k i.val).abs))
    have hAnti : Antitone Bad := by
      intro R S hRS v
      rintro ⟨k, i, hi⟩
      exact ⟨k, i, (show (R : ℝ) ≤ S by exact_mod_cast hRS).trans hi⟩
    have hEmpty : ⋂ R, Bad R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro v hv
      obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin b × Fin (q + 1)))
        (fun p => |Prefix q v p.1 p.2.val|) Finset.univ_nonempty
      obtain ⟨R, hR⟩ := exists_nat_gt |Prefix q v p.1 p.2.val|
      obtain ⟨k, i, hi⟩ := Set.mem_iInter.mp hv R
      exact (not_le_of_gt hR) (hi.trans (hp (k, i) (Finset.mem_univ _)))
    let μ := ProbabilityMeasure.pi (G q)
    have ht : Tendsto (fun R => (μ : Measure _) (Bad R)) atTop (𝓝 0) := by
      have hh := tendsto_measure_iInter_atTop (μ := (μ : Measure _))
        (fun R => (hClosed R).measurableSet.nullMeasurableSet) hAnti
        ⟨0, (measure_lt_top _ _).ne⟩
      simpa only [hEmpty, measure_empty, Function.comp_def] using hh
    obtain ⟨R, hR⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < δ / 2 by positivity)))).exists
    let ν (n : ℕ) := P.map (hIncM q n).aemeasurable
    have hLimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (hIncCLT q (by omega)) (hClosed R)
    have hEv : ∀ᶠ n : ℕ in atTop, (ν n : Measure _) (Bad R) < ENNReal.ofReal (δ / 2) := by
      exact eventually_lt_of_limsup_lt (lt_of_le_of_lt hLimsup hR)
    have hSize : ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ m n k := by
      rw [eventually_all]
      exact fun k => tendsto_atTop.mp (hm k) 1
    refine ⟨(R : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [hqSmall q le_rfl, hEv, hSize, eventually_ge_atTop (1 : ℕ)] with n hn₁ hn₂ hn₃ hn₄
    have hSub : BadNorm n ((R : ℝ) + 1) ⊆ E n q 1 ∪ Inc' q n ⁻¹' Bad R := by
      intro w
      rintro ⟨k, l, hl, hlarge⟩
      by_cases hw : w ∈ E n q 1
      · exact Or.inl hw
      · obtain ⟨i, _, _, _, _, _, hi, _⟩ := hSampleToGrid n q (by omega) 1 (by norm_num)
          w hw k (by have hh := hn₃ k; omega) l hl
        right
        refine ⟨k, i, ?_⟩
        rw [hPrefixData n q (by omega)]
        have ht := abs_sub (Z n k l w - Z n k (r n k q i.val) w) (-(Z n k (r n k q i.val) w))
        rw [abs_neg] at ht
        have he : Z n k l w - Z n k (r n k q i.val) w - -Z n k (r n k q i.val) w = Z n k l w := by ring
        rw [he] at ht
        linarith only [ht, hi, hlarge]
    have hPre : (P : Measure OmegaData) (Inc' q n ⁻¹' Bad R) ≤ ENNReal.ofReal (δ / 2) := by
      have he := Measure.map_apply (μ := (P : Measure OmegaData)) (hIncM q n) (hClosed R).measurableSet
      simpa only [ν, ProbabilityMeasure.toMeasure_map, he] using hn₂.le
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hn₁ hPre))
  let Score (p z x : ℝ) : ℝ := |x| / Real.sqrt z - penalty (p * z)
  have hScoreClose (M τ : ℝ) (hM : 0 < M) (hτ : 0 < τ) : ∃ η > 0,
      ∀ (p p' z z' x x' : ℝ), p ∈ Set.Icc c 1 → p' ∈ Set.Icc c 1 →
        z ∈ Set.Icc d 1 → z' ∈ Set.Icc d 1 → |x'| ≤ 2 * M →
        |x - x'| < η → |z - z'| < η → |p - p'| < η →
        |Score p z x - Score p' z' x'| < τ := by
    let K : Set (ℝ × ℝ × ℝ) := Set.Icc c 1 ×ˢ Set.Icc d 1 ×ˢ Set.Icc (-(2 * M + 1)) (2 * M + 1)
    have hK : IsCompact K := CompactIccSpace.isCompact_Icc.prod
      (CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc)
    let f (v : ℝ × ℝ × ℝ) := Score v.1 v.2.1 v.2.2
    have hf : ContinuousOn f K := by
      intro v hv
      have hp : 0 < v.1 := hc.trans_le hv.1.1
      have hz : 0 < v.2.1 := hdPos.trans_le hv.2.1.1
      have h₁ : ContinuousAt (fun v : ℝ × ℝ × ℝ => |v.2.2| / Real.sqrt v.2.1) v := by
        apply ContinuousAt.div
        · fun_prop
        · fun_prop
        · exact (Real.sqrt_pos.mpr hz).ne'
      have hmul : ContinuousAt (fun a : ℝ × ℝ × ℝ => a.1 * a.2.1) v := by fun_prop
      have h₂ : ContinuousAt (fun v : ℝ × ℝ × ℝ => penalty (v.1 * v.2.1)) v :=
        ContinuousAt.comp (f := fun a : ℝ × ℝ × ℝ => a.1 * a.2.1)
          (hPenaltyC _ (mul_pos hp hz)) hmul
      exact (h₁.sub h₂).continuousWithinAt
    obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hf) τ hτ
    refine ⟨min η 1, lt_min hη (by norm_num), ?_⟩
    intro p p' z z' x x' hp hp' hz hz' hx' hx hzerr hperr
    have hx1 := hx.trans_le (min_le_right η 1)
    have hxM : |x| ≤ 2 * M + 1 := by
      have hh := abs_sub (x - x') (-x')
      rw [abs_neg, show x - x' - -x' = x by ring] at hh
      linarith only [hx1, hx', hh]
    have ha : (p, z, x) ∈ K := ⟨hp, hz, (abs_le.mp hxM)⟩
    have hb' : (p', z', x') ∈ K := ⟨hp', hz', abs_le.mp (by linarith only [hx'] : |x'| ≤ 2 * M + 1)⟩
    have hd : dist (p, z, x) (p', z', x') < η := by
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
      exact ⟨hperr.trans_le (min_le_left _ _), hzerr.trans_le (min_le_left _ _), hx.trans_le (min_le_left _ _)⟩
    simpa only [Real.dist_eq, f] using hclose _ ha _ hb' hd
  have hIncrClose (a₁ a₂ b₁ b₂ α β : ℝ) (h₁ : |a₁ - b₁| ≤ α) (h₂ : |a₂ - b₂| ≤ β) :
      |(a₂ - a₁) - (b₂ - b₁)| ≤ α + β := by
    rw [show (a₂ - a₁) - (b₂ - b₁) = (a₂ - b₂) - (a₁ - b₁) by ring]
    exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have hDataCompare (M τ η eps : ℝ) (hη : 0 < η) (heps : 0 < eps) (he : 3 * eps < η)
      (hclose : ∀ (p p' z z' x x' : ℝ), p ∈ Set.Icc c 1 → p' ∈ Set.Icc c 1 →
        z ∈ Set.Icc d 1 → z' ∈ Set.Icc d 1 → |x'| ≤ 2 * M →
        |x - x'| < η → |z - z'| < η → |p - p'| < η →
        |Score p z x - Score p' z' x'| < τ)
      (n q : ℕ) (hn : 0 < n) (hq : 0 < q) (hqη : 1 / (q : ℝ) + 1 / (q : ℝ) < η)
      (hmq : ∀ k, q ≤ m n k) (hell : ∀ k, ell n k ∈ Set.Icc c 1)
      (hErr : ∀ k, |ell n k - L k| < η) (w : OmegaData)
      (hw : w ∉ E n q eps) (hwM : w ∉ BadNorm n M) : |D n w - DG q hq n w| ≤ τ := by
    have hmp (k : Fin b) : 0 < m n k := hq.trans_le (hmq k)
    have hLmem (k : Fin b) : L k ∈ Set.Icc c 1 := ⟨by linarith [hcL k], hLLeOne k⟩
    have hBound (k : Fin b) (i j : ℕ) (hi : i ≤ m n k) (hj : j ≤ m n k) :
        |Z n k j w - Z n k i w| ≤ 2 * M := by
      have h₁ : |Z n k i w| ≤ M := le_of_not_gt (fun hh => hwM ⟨k, i, hi, hh⟩)
      have h₂ : |Z n k j w| ≤ M := le_of_not_gt (fun hh => hwM ⟨k, j, hj, hh⟩)
      exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
    have hlen (k : Fin b) (i j : ℕ) : len n k i j = (j : ℝ) / (m n k : ℝ) - (i : ℝ) / (m n k : ℝ) := by
      dsimp only [len]
      rw [sub_div]
    have hlenLe (k : Fin b) (i j : ℕ) (hj : j ≤ m n k) : len n k i j ≤ 1 := by
      have hm' : (0 : ℝ) < m n k := by exact_mod_cast hmp k
      apply (div_le_iff₀ hm').2
      have h₁ : (j : ℝ) ≤ m n k := by exact_mod_cast hj
      have h₂ : (0 : ℝ) ≤ i := by positivity
      linarith only [h₁, h₂]
    have hgrid (p : Iq q) : fGrid q p (Inc' q n w) =
        Score (L p.val.1) (u q p.val.2.2 - u q p.val.2.1)
          (Z n p.val.1 (r n p.val.1 q p.val.2.2.val) w -
            Z n p.val.1 (r n p.val.1 q p.val.2.1.val) w) := by
      dsimp only [fGrid, Score]
      rw [hPrefixData n q hn, hPrefixData n q hn]
    have hrle (k : Fin b) (i : Fin (q + 1)) : r n k q i.val ≤ m n k := by
      rw [← hrLast n k q hq]
      exact hrMono n k q (by have hh := i.isLt; omega)
    apply abs_le.2
    constructor
    · suffices hLo : DG q hq n w ≤ D n w + τ by linarith only [hLo]
      change Grid q hq (Inc' q n w) ≤ _
      apply Finset.sup'_le
      rintro ⟨⟨k, i, j⟩, hp⟩ _
      have hp' : d ≤ u q j - u q i := hp
      obtain ⟨l, _, hl, _, hli, _, hli', _, hz₁, _⟩ :=
        hGridToSample n q hq eps heps.le w hw k (hmq k) i
      obtain ⟨_, l', _, hl', _, hlj, _, hlj', _, hz₂⟩ :=
        hGridToSample n q hq eps heps.le w hw k (hmq k) j
      have hz : d ≤ len n k l l' := by rw [hlen]; linarith only [hp', hli, hlj]
      have hlt : l < l' := by
        have hm' : (0 : ℝ) < m n k := by exact_mod_cast hmp k
        have hh := (lt_div_iff₀ hm').mp (hdPos.trans_le hz)
        have hreal : (l : ℝ) < l' := by nlinarith only [hh, mul_pos hdPos hm']
        exact_mod_cast hreal
      have hh := hclose (ell n k) (L k) (len n k l l') (u q j - u q i)
        (Z n k l' w - Z n k l w) (Z n k (r n k q j.val) w - Z n k (r n k q i.val) w)
        (hell k) (hLmem k) ⟨hz, hlenLe k l l' hl'⟩ ⟨hp', by linarith [hU1 q hq j, hU0 q i]⟩
        (hBound k _ _ (hrle k i) (hrle k j))
        (lt_of_le_of_lt (hIncrClose _ _ _ _ 0 eps (by rw [hz₁, sub_self, abs_zero]) hz₂) (by linarith only [heps, he]))
        (by rw [hlen, abs_of_nonneg (by linarith only [hli, hlj])]; linarith only [hli', hlj', hqη])
        (hErr k)
      have hD' : AScore n k l l' w ≤ D n w := by
        rw [hDRep n hn]
        exact le_csSup (hASFinite n w).bddAbove ⟨k, l, l', hlt, hl', hz, rfl⟩
      rw [hgrid]
      change |AScore n k l l' w - _| < τ at hh
      linarith only [(abs_lt.mp hh).1, hD']
    · suffices hHi : D n w ≤ DG q hq n w + τ by linarith only [hHi]
      rw [hDRep n hn]
      apply csSup_le (hASNonempty n hmp w)
      rintro _ ⟨k, l, l', hll, hl', hdlen, rfl⟩
      have hl : l ≤ m n k := (Nat.le_of_lt hll).trans hl'
      obtain ⟨i, _, hi, _, hi', _, hz₁, _⟩ := hSampleToGrid n q hq eps heps.le w hw k (hmp k) l hl
      obtain ⟨_, j, _, hj, _, hj', _, hz₂⟩ := hSampleToGrid n q hq eps heps.le w hw k (hmp k) l' hl'
      have hdij : d ≤ u q j - u q i := by rw [hlen] at hdlen; linarith only [hi, hj, hdlen]
      let p : Iq q := ⟨(k, i, j), hdij⟩
      have hh := hclose (ell n k) (L k) (len n k l l') (u q j - u q i)
        (Z n k l' w - Z n k l w) (Z n k (r n k q j.val) w - Z n k (r n k q i.val) w)
        (hell k) (hLmem k) ⟨hdlen, hlenLe k l l' hl'⟩ ⟨hdij, by linarith [hU1 q hq j, hU0 q i]⟩
        (hBound k _ _ (hrle k i) (hrle k j))
        (lt_of_le_of_lt (hIncrClose _ _ _ _ eps (2 * eps) hz₁ hz₂) (by linarith only [he]))
        (by rw [hlen, abs_of_nonpos (by linarith only [hi, hj])]; linarith only [hi', hj', hqη])
        (hErr k)
      have hDG : fGrid q p (Inc' q n w) ≤ DG q hq n w :=
        Finset.le_sup' (fun p => fGrid q p (Inc' q n w)) (Finset.mem_univ p)
      rw [hgrid] at hDG
      change |AScore n k l l' w - _| < τ at hh
      dsimp only [p] at hDG
      linarith only [(abs_lt.mp hh).2, hDG]
  have hApprox (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
      ∃ N : ℕ, ∀ j ≥ N, ∀ᶠ n : ℕ in atTop,
        (P : Measure OmegaData) {w | τ < |D n w - DG (j + 1) (by omega) n w|} ≤ ENNReal.ofReal δ := by
    obtain ⟨M, hM, hMt⟩ := hTight (δ / 2) (by positivity)
    obtain ⟨η, hη, hclose⟩ := hScoreClose M τ hM hτ
    let eps := η / 4
    have heps : 0 < eps := by dsimp [eps]; positivity
    obtain ⟨q₀, hq₀, hqS⟩ := hCellSmall eps (δ / 2) heps (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hInvMesh.add hInvMesh) (η) hη
    refine ⟨max q₀ N, fun j hj => ?_⟩
    have hj₀ : q₀ ≤ j + 1 := by have hh := le_max_left q₀ N; omega
    have hjN : N ≤ j := (le_max_right q₀ N).trans hj
    have hmesh := hN j hjN
    rw [Real.dist_eq, add_zero, sub_zero, abs_of_nonneg (by positivity)] at hmesh
    have hSize : ∀ᶠ n : ℕ in atTop, ∀ k, j + 1 ≤ m n k := by
      rw [eventually_all]
      exact fun k => tendsto_atTop.mp (hm k) (j + 1)
    filter_upwards [hMt, hqS (j + 1) hj₀, hSize, hEll, hEllError η hη, eventually_ge_atTop (1 : ℕ)]
      with n hnM hnE hnSize hnEll hnErr hn
    have hSub : {w | τ < |D n w - DG (j + 1) (by omega) n w|} ⊆ E n (j + 1) eps ∪ BadNorm n M := by
      intro w hw
      by_contra! hh
      have h := hDataCompare M τ η eps hη heps (by dsimp [eps]; linarith) hclose n (j + 1)
        (by omega) (by omega) hmesh hnSize hnEll hnErr w (fun he => hh (Or.inl he)) (fun he => hh (Or.inr he))
      exact (not_lt_of_ge h) hw
    have hadd : ENNReal.ofReal (δ / 2) + (ENNReal.ofReal (δ / 2 / 2) + ENNReal.ofReal (δ / 2 / 2)) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hnE hnM).trans_eq hadd))
  let μ := Q.map hS
  let μj (j : ℕ) := Q.map (hSGM (j + 1) (by omega)).aemeasurable
  let ν (n : ℕ) := P.map (hD n).aemeasurable
  let νj (j n : ℕ) := P.map (hDGM (j + 1) (by omega) n).aemeasurable
  have hμj : Tendsto μj atTop (𝓝 μ) := by
    have hm := tendstoInMeasure_of_tendsto_ae
      (fun j => (hSGM (j + 1) (by omega)).aestronglyMeasurable) hBrownGrid
    exact (hm.tendstoInDistribution (fun j => (hSGM (j + 1) (by omega)).aemeasurable)).tendsto
  have hνj (j : ℕ) : Tendsto (νj j) atTop (𝓝 (μj j)) := hGridCLT (j + 1) (by omega)
  refine ⟨fun n => (hD n).aemeasurable, hS, ?_⟩
  change Tendsto ν atTop (𝓝 μ)
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F₀ hF₀
  let thick (l : ℕ) := Metric.cthickening (1 / ((l + 1 : ℕ) : ℝ)) F₀
  have hThickClosed (l : ℕ) : IsClosed (thick l) := Metric.isClosed_cthickening
  have hThickAnti : Antitone thick := by
    intro l l' hll'
    apply Metric.cthickening_mono _
    have hh : (l : ℝ) ≤ l' := by exact_mod_cast hll'
    simp only [Nat.cast_add, Nat.cast_one]
    gcongr
  have hThickInter : ⋂ l, thick l = F₀ := by
    ext x
    constructor
    · intro hx
      by_contra hxF
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF₀.isOpen_compl x hxF
      obtain ⟨l, hl⟩ := (hInvMesh.eventually (gt_mem_nhds hε)).exists
      have hxl := Set.mem_iInter.mp hx l
      change x ∈ Metric.cthickening (1 / ((l + 1 : ℕ) : ℝ)) F₀ at hxl
      rw [hF₀.cthickening_eq_biUnion_closedBall (by positivity)] at hxl
      obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp hxl
      have hxy : dist y x < ε := by rw [dist_comm]; exact (Metric.mem_closedBall.mp hy').trans_lt hl
      exact (hball (Metric.mem_ball.mpr hxy)) hy
    · intro hx
      apply Set.mem_iInter.mpr
      intro l
      exact Metric.mem_cthickening_of_dist_le x x _ _ hx (by rw [dist_self]; positivity)
  have hThickLim : Tendsto (fun l => (μ : Measure ℝ) (thick l)) atTop (𝓝 ((μ : Measure ℝ) F₀)) := by
    have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure ℝ))
      (fun l => (hThickClosed l).measurableSet.nullMeasurableSet) hThickAnti
      ⟨0, (measure_lt_top _ _).ne⟩
    simpa only [hThickInter, Function.comp_def] using ht
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  let δ : ℝ := (ε : ℝ) / 3
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (by exact_mod_cast hε) (by norm_num)
  have hPad (a : ENNReal) (ha : a < ⊤) : a < a + ENNReal.ofReal δ := by
    simpa only [zero_add] using ENNReal.add_lt_add_right ha.ne (ENNReal.ofReal_pos.mpr hδ) |>.trans_eq (add_comm _ _)
  obtain ⟨l, hl⟩ := (hThickLim.eventually (gt_mem_nhds (hPad _ hfinite))).exists
  let τ : ℝ := 1 / ((l + 1 : ℕ) : ℝ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨N, hN⟩ := hApprox τ δ hτ hδ
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμj (hThickClosed l)
  have hgood : ∀ᶠ j : ℕ in atTop, (μj j : Measure ℝ) (thick l) < (μ : Measure ℝ) (thick l) + ENNReal.ofReal δ :=
    eventually_lt_of_limsup_lt (hlim.trans_lt (hPad _ (measure_lt_top _ _)))
  obtain ⟨j, hjN, hj⟩ := ((eventually_ge_atTop N).and hgood).exists
  have hνlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hνj j) (hThickClosed l)
  have hνgood : ∀ᶠ n : ℕ in atTop, (νj j n : Measure ℝ) (thick l) <
      (μ : Measure ℝ) (thick l) + ENNReal.ofReal δ :=
    eventually_lt_of_limsup_lt (hνlim.trans_lt hj)
  have hbound : ∀ᶠ n : ℕ in atTop, (ν n : Measure ℝ) F₀ ≤
      ((μ : Measure ℝ) (thick l) + ENNReal.ofReal δ) + ENNReal.ofReal δ := by
    filter_upwards [hνgood, hN j hjN] with n hn hn'
    have hsub : D n ⁻¹' F₀ ⊆ DG (j + 1) (by omega) n ⁻¹' thick l ∪
        {w | τ < |D n w - DG (j + 1) (by omega) n w|} := by
      intro w hw
      by_cases h : τ < |D n w - DG (j + 1) (by omega) n w|
      · exact Or.inr h
      · left
        exact Metric.mem_cthickening_of_dist_le _ (D n w) τ F₀ hw (by
          rw [dist_comm, Real.dist_eq]; exact le_of_not_gt h)
    dsimp only [ν]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hD n) hF₀.measurableSet]
    have hpre : (P : Measure OmegaData) (DG (j + 1) (by omega) n ⁻¹' thick l) ≤
        (μ : Measure ℝ) (thick l) + ENNReal.ofReal δ := by
      simpa only [νj, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hDGM (j + 1) (by omega) n) (hThickClosed l).measurableSet] using hn.le
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hpre hn'))
  have hεeq : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ = (ε : ENNReal) := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le,
      show δ + δ + δ = (ε : ℝ) by dsimp [δ]; ring, ENNReal.ofReal_coe_nnreal]
  apply (limsup_le_of_le (by exact ⟨0, by simp⟩) hbound).trans
  calc
    _ ≤ (((μ : Measure ℝ) F₀ + ENNReal.ofReal δ) + ENNReal.ofReal δ) + ENNReal.ofReal δ :=
      add_le_add (add_le_add hl.le le_rfl) le_rfl
    _ = _ := by rw [← hεeq]; ac_rfl
  /- @proof-region region.target-node.session.c6047ba2a9ef636e end -/

end Statlib.Imported

