import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_162007864_a594f603_ab456bca
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2559260537_a0fd43ef_af03555f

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
theorem uniform_likelihood_approximation_b1a95bb7 : ∀ {OmegaData : Type*} [MeasurableSpace OmegaData]
    (P : ProbabilityMeasure OmegaData)
    (nu : Measure ℝ) (hnu : nu ≠ 0)
    (hOpen : IsOpen (t21NaturalSpace nu))
    (hInterval : Convex ℝ (t21NaturalSpace nu))
    (hMinimal : StrictConvexOn ℝ (t21NaturalSpace nu) (t21Cumulant nu))
    (K : ℕ) (signal : T21Signal (t21NaturalSpace nu) K)
    (Y : (n : ℕ) → Fin n → OmegaData → ℝ)
    (hYMeas : ∀ (n : ℕ) (i : Fin n), Measurable (Y n i))
    (hYIndep : ∀ n : ℕ, 0 < n → iIndepFun (Y n) (P : Measure OmegaData))
    (hYLaw : ∀ (n : ℕ) (i : Fin n),
      Measure.map (Y n i) (P : Measure OmegaData) =
        t21Law nu (signal.value (t21Time i)))
    (hBlockCover : ∀ (n : ℕ) (i : Fin n),
      ∃ k : Fin (K + 1), signal.inSegment k (t21Time i))
    (hBlockDisjoint : ∀ (n : ℕ) (i : Fin n) (k m : Fin (K + 1)),
      signal.inSegment k (t21Time i) → signal.inSegment m (t21Time i) → k = m)
    (hBlockContig : ∀ (n : ℕ) (k : Fin (K + 1)) (i l j : Fin n),
      i ≤ l → l ≤ j → signal.inSegment k (t21Time i) →
      signal.inSegment k (t21Time j) → signal.inSegment k (t21Time l))
    (hBlockLevel : ∀ (n : ℕ) (k : Fin (K + 1)) (i : Fin n),
      signal.inSegment k (t21Time i) → signal.value (t21Time i) = signal.level k)
    (c : ℕ → ℝ) (hcPos : ∀ n : ℕ, 0 < n → 0 < c n)
    (hcRate : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (3 : ℕ) / c n)
      atTop (𝓝 0)),
    let mu : ℝ → ℝ := fun theta => ∫ x : ℝ, x ∂(t21Law nu theta)
    let sigma : ℝ → ℝ := fun theta => Real.sqrt (variance (id : ℝ → ℝ) (t21Law nu theta))
    let X : (n : ℕ) → Fin n → OmegaData → ℝ := fun n i w =>
      let theta := signal.value (t21Time i)
      (Y n i w - mu theta) / sigma theta
    let A : ℕ → OmegaData → ℝ := fun n w =>
      t21Statistic nu signal (c n) (fun i : Fin n => Y n i w)
    let D : ℕ → OmegaData → ℝ := fun n w =>
      sSup {z : ℝ | ∃ (k : Fin (K + 1)) (i j : Fin n),
        let r : ℝ := ((j.val - i.val + 1 : ℕ) : ℝ)
        i ≤ j ∧ signal.inSegment k (t21Time i) ∧ signal.inSegment k (t21Time j) ∧
        r / (n : ℝ) ≥ c n ∧
        z = |(Finset.Icc i j).sum (fun l : Fin n => X n l w)| / Real.sqrt r -
          Real.sqrt (2 * Real.log ((n : ℝ) * Real.exp 1 / r))}
    (∀ n : ℕ, Measurable (A n) ∧ Measurable (D n)) ∧
      TendstoInMeasure (P : Measure OmegaData) (fun n w => A n w - D n w)
        atTop (fun _ : OmegaData => (0 : ℝ)) := by
  /- @proof-region region.target-node.session.b286c8d9a2be1115 begin -/
  classical
  intro Ω m P nu hnu hOpen hInterval hMinimal K signal Y hYMeas hYIndep hYLaw
    hBlockCover hBlockDisjoint hBlockContig hBlockLevel c hcPos hcRate mu sigma X A D
  have hFamily := exponential_family_standardization_a594f603 nu hnu hOpen hInterval hMinimal
  obtain ⟨hStandard, hCubic⟩ := hFamily
  obtain ⟨a, C, ha, hC, hLocal⟩ := hCubic K signal.level signal.level_mem
  let r (n : ℕ) (i j : Fin n) : ℝ := ((j.val - i.val + 1 : ℕ) : ℝ)
  let T (n : ℕ) := {p : Fin (K + 1) × Fin n × Fin n //
    p.2.1 ≤ p.2.2 ∧ signal.inSegment p.1 (t21Time p.2.1) ∧
      signal.inSegment p.1 (t21Time p.2.2) ∧ r n p.2.1 p.2.2 / (n : ℝ) ≥ c n}
  let penalty (n : ℕ) (i j : Fin n) : ℝ :=
    Real.sqrt (2 * Real.log ((n : ℝ) * Real.exp 1 / r n i j))
  let S (n : ℕ) (i j : Fin n) (w : Ω) : ℝ := ∑ l ∈ Finset.Icc i j, X n l w
  let f (n : ℕ) (p : T n) (w : Ω) : ℝ :=
    Real.sqrt (2 * (t21LocalLR nu (fun i => Y n i w) p.1.2.1 p.1.2.2
      (signal.level p.1.1)).toReal) - penalty n p.1.2.1 p.1.2.2
  let g (n : ℕ) (p : T n) (w : Ω) : ℝ :=
    |S n p.1.2.1 p.1.2.2 w| / Real.sqrt (r n p.1.2.1 p.1.2.2) -
      penalty n p.1.2.1 p.1.2.2
  have hArange (n : ℕ) (w : Ω) : A n w = sSup (Set.range (fun p : T n => f n p w)) := by
    apply congrArg (sSup : Set ℝ → ℝ)
    ext z
    constructor
    · rintro ⟨k, i, j, hij, hi, hj, hc, rfl⟩
      exact ⟨⟨(k, i, j), hij, hi, hj, hc⟩, rfl⟩
    · rintro ⟨⟨⟨k, i, j⟩, hij, hi, hj, hc⟩, rfl⟩
      exact ⟨k, i, j, hij, hi, hj, hc, rfl⟩
  have hDrange (n : ℕ) (w : Ω) : D n w = sSup (Set.range (fun p : T n => g n p w)) := by
    apply congrArg (sSup : Set ℝ → ℝ)
    ext z
    constructor
    · rintro ⟨k, i, j, hij, hi, hj, hc, rfl⟩
      exact ⟨⟨(k, i, j), hij, hi, hj, hc⟩, rfl⟩
    · rintro ⟨⟨⟨k, i, j⟩, hij, hi, hj, hc⟩, rfl⟩
      exact ⟨k, i, j, hij, hi, hj, hc, rfl⟩
  have hXmeas (n : ℕ) (i : Fin n) : Measurable (X n i) :=
    ((hYMeas n i).sub measurable_const).div measurable_const
  have hSmeas (n : ℕ) (i j : Fin n) : Measurable (S n i j) :=
    Finset.measurable_sum _ (fun l _ => hXmeas n l)
  have hgMeas (n : ℕ) (p : T n) : Measurable (g n p) :=
    (((hSmeas n _ _).abs).div measurable_const).sub measurable_const
  have hsupMeas {ι : Type} [Finite ι] (F : ι → Ω → ℝ)
      (hF : ∀ i, Measurable (F i)) : Measurable (fun w => sSup (Set.range (fun i => F i w))) := by
    change Measurable (fun w => ⨆ i, F i w)
    exact Measurable.iSup hF
  have hDMeas (n : ℕ) : Measurable (D n) := by
    have h : D n = fun w => sSup (Set.range (fun p : T n => g n p w)) := funext (hDrange n)
    rw [h]
    exact hsupMeas _ (hgMeas n)
  have hψ : ContinuousOn (t21Cumulant nu) (t21NaturalSpace nu) :=
    hMinimal.convexOn.continuousOn hOpen
  have hLRMeas (n : ℕ) (i j : Fin n) (θ : ℝ) :
      Measurable (fun w => t21LocalLR nu (fun l => Y n l w) i j θ) := by
    let L (η : ℝ) (w : Ω) : ℝ := ∑ l ∈ Finset.Icc i j, (η * Y n l w - t21Cumulant nu η)
    let F (η : ℝ) (w : Ω) : ℝ := L η w - L θ w
    let Q := {q : ℚ // (q : ℝ) ∈ t21NaturalSpace nu}
    have hL (η : ℝ) : Measurable (L η) :=
      Finset.measurable_sum _ (fun l _ => (measurable_const.mul (hYMeas n l)).sub measurable_const)
    have hcont (w : Ω) : ContinuousOn (fun η => F η w) (t21NaturalSpace nu) := by
      have heq (η : ℝ) : L η w = η * (∑ l ∈ Finset.Icc i j, Y n l w) -
          ((Finset.Icc i j).card : ℝ) * t21Cumulant nu η := by
        simp [L, Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [F, heq]
      exact ((continuous_id.mul continuous_const).continuousOn.sub
        (continuousOn_const.mul hψ)).sub continuousOn_const
    have hrepr (w : Ω) : t21LocalLR nu (fun l => Y n l w) i j θ =
        ⨆ q : Q, ((F (q.val : ℝ) w : ℝ) : EReal) := by
      change sSup ((fun η => (F η w : EReal)) '' t21NaturalSpace nu) = _
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨η, hη, rfl⟩
        by_contra! hn
        let U := t21NaturalSpace nu ∩ (fun ξ => F ξ w) ⁻¹' Set.Ioi (⨆ q : Q, (F (q.val : ℝ) w : EReal)).toReal
        have hneTop : (⨆ q : Q, (F (q.val : ℝ) w : EReal)) ≠ ⊤ := by
          intro e
          rw [e] at hn
          exact (not_lt_of_ge le_top) hn
        by_cases hneBot : (⨆ q : Q, (F (q.val : ℝ) w : EReal)) = ⊥
        · obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hOpen ⟨η, hη⟩
          have hh := le_iSup (fun q : Q => (F (q.val : ℝ) w : EReal)) ⟨q, hq⟩
          rw [hneBot] at hh
          exact EReal.coe_ne_bot _ (le_antisymm hh bot_le)
        · have hc := EReal.coe_toReal hneTop hneBot
          have hηU : η ∈ U := ⟨hη, EReal.coe_lt_coe_iff.mp (hc ▸ hn)⟩
          obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
            ((hcont w).isOpen_inter_preimage hOpen isOpen_Ioi) ⟨η, hηU⟩
          have hq' : (q : ℝ) ∈ U := hq
          have hlt := EReal.coe_lt_coe_iff.mpr hq'.2
          rw [hc] at hlt
          exact (not_lt_of_ge (le_iSup (fun q : Q => (F (q.val : ℝ) w : EReal)) ⟨q, hq'.1⟩)) hlt
      · exact iSup_le (fun q => le_sSup ⟨(q.val : ℝ), q.property, rfl⟩)
    simp only [show (fun w => t21LocalLR nu (fun l => Y n l w) i j θ) =
        (fun w => ⨆ q : Q, (F (q.val : ℝ) w : EReal)) from funext hrepr]
    exact Measurable.iSup (fun q => ((hL (q.val : ℝ)).sub (hL θ)).coe_real_ereal)
  have hAMeas (n : ℕ) : Measurable (A n) := by
    have he : A n = fun w => sSup (Set.range (fun p : T n => f n p w)) := funext (hArange n)
    rw [he]
    apply hsupMeas
    intro p
    exact ((measurable_const.mul (hLRMeas n _ _ _).ereal_toReal).sqrt).sub measurable_const
  refine ⟨fun n => ⟨hAMeas n, hDMeas n⟩, ?_⟩
  let Z (θ x : ℝ) : ℝ := (x - mu θ) / sigma θ
  let B (θ : ℝ) : Set ℝ := {t | θ + t / sigma θ ∈ t21NaturalSpace nu}
  let κ (θ : ℝ) : ℝ → ℝ := cgf (Z θ) (t21Law nu θ)
  have hZmeas (θ : ℝ) : Measurable (Z θ) :=
    (measurable_id.sub measurable_const).div measurable_const
  have hInd (n : ℕ) (hn : 0 < n) : iIndepFun (X n) (P : Measure Ω) :=
    (hYIndep n hn).comp (fun i => Z (signal.value (t21Time i))) (fun _ => hZmeas _)
  have hpar (θ : ℝ) (hθ : θ ∈ t21NaturalSpace nu) :
      0 < sigma θ ∧ ConvexOn ℝ (B θ) (κ θ) ∧ κ θ 0 = 0 ∧
        ∀ t ∈ B θ, Integrable (fun x => Real.exp (t * Z θ x)) (t21Law nu θ) ∧
          0 < mgf (Z θ) (t21Law nu θ) t ∧
          κ θ t = t21Cumulant nu (θ + t / sigma θ) - t21Cumulant nu θ - t * mu θ / sigma θ := by
    obtain ⟨_, _, _, hs, _, hv, hm, _, hz, _⟩ := hStandard θ hθ
    exact ⟨hs, hv, hz, hm⟩
  have hTaylor (k : Fin (K + 1)) : Set.Icc (-a) a ⊆ B (signal.level k) ∧
      ∀ t ∈ Set.Icc (-a) a, |κ (signal.level k) t - t ^ 2 / 2| ≤ C * |t| ^ 3 := hLocal k
  let b : ℝ := min a (1 / (4 * C))
  have hb : 0 < b := lt_min ha (by positivity)
  have hba : b ≤ a := min_le_left _ _
  have hbC : C * b ≤ 1 / 4 := by
    have hh : b ≤ 1 / (4 * C) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hh
    nlinarith
  have hcub (t : ℝ) (ht : |t| ≤ b) : C * |t| ^ 3 ≤ t ^ 2 / 4 := by
    have hh : C * |t| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ht hC.le).trans hbC
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg t)
    rw [show |t| ^ 3 = |t| * t ^ 2 by rw [← sq_abs t]; ring] at *
    nlinarith
  have hmem (t : ℝ) (ht : |t| ≤ b) : t ∈ Set.Icc (-a) a := by
    have hh := abs_le.mp (ht.trans hba)
    exact hh
  let pairs (n : ℕ) : Set (Fin n × Fin n) := {ij | ∃ k : Fin (K + 1),
    ij.1 ≤ ij.2 ∧ signal.inSegment k (t21Time ij.1) ∧
      signal.inSegment k (t21Time ij.2) ∧ c n ≤ r n ij.1 ij.2 / (n : ℝ)}
  have hpairs (n : ℕ) (i j : Fin n) (_ : 0 < n) (hij : (i, j) ∈ pairs n) :
      i ≤ j ∧ c n ≤ r n i j / (n : ℝ) := by
    obtain ⟨k, h₁, _, _, h₄⟩ := hij
    exact ⟨h₁, h₄⟩
  have hrowmgf (n : ℕ) (i j l : Fin n) (t : ℝ) (_ : 0 < n)
      (hij : (i, j) ∈ pairs n) (hil : i ≤ l) (hlj : l ≤ j) (ht : |t| ≤ b) :
      Integrable (fun w => Real.exp (t * X n l w)) (P : Measure Ω) ∧
      (∫ w, Real.exp (t * X n l w) ∂(P : Measure Ω)) ≤ Real.exp (t ^ 2) := by
    obtain ⟨k, _, hi, hj, _⟩ := hij
    let θ := signal.level k
    have hθ := hBlockLevel n k l (hBlockContig n k i l j hil hlj hi hj)
    have hmap := hYLaw n l
    rw [hθ] at hmap
    have hXeq (w : Ω) : X n l w = Z θ (Y n l w) := by
      change Z (signal.value (t21Time l)) (Y n l w) = _
      rw [hθ]
    have hti := hmem t ht
    obtain ⟨hint, hpos, _⟩ := (hpar θ (signal.level_mem k)).2.2.2 t ((hTaylor k).1 hti)
    let F (x : ℝ) := Real.exp (t * Z θ x)
    have hF : Measurable F := Real.measurable_exp.comp (measurable_const.mul (hZmeas θ))
    have hintMap : Integrable F (Measure.map (Y n l) (P : Measure Ω)) := by
      rw [hmap]
      exact hint
    simp only [hXeq]
    refine ⟨(integrable_map_measure hF.aestronglyMeasurable (hYMeas n l).aemeasurable).mp hintMap, ?_⟩
    have heq := integral_map (μ := (P : Measure Ω)) (hYMeas n l).aemeasurable hF.aestronglyMeasurable
    rw [hmap] at heq
    change (∫ w, F (Y n l w) ∂(P : Measure Ω)) ≤ _
    rw [← heq]
    change mgf (Z θ) (t21Law nu θ) t ≤ _
    have hk : κ θ t ≤ t ^ 2 := by
      have hh := (abs_le.mp ((hTaylor k).2 t hti)).2
      linarith [hcub t ht, sq_nonneg t]
    calc
      mgf (Z θ) (t21Law nu θ) t = Real.exp (κ θ t) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr hk
  let E (n : ℕ) : Set Ω := if n = 0 then ∅ else
    {w | ∃ i j : Fin n, (i, j) ∈ pairs n ∧
      4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (r n i j) < |S n i j w|}
  have hE : Tendsto (fun n => (P : Measure Ω) (E n)) atTop (𝓝 0) :=
    (uniform_interval_chernoff_a0fd43ef P X hXmeas hInd c hcPos hcRate pairs hpairs b hb hrowmgf).2.1
  have hGood (n : ℕ) (hn : 0 < n) (w : Ω) (hw : w ∉ E n) (p : T n) :
      |S n p.1.2.1 p.1.2.2 w| ≤
        4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (r n p.1.2.1 p.1.2.2) := by
    apply le_of_not_gt
    intro hv
    apply hw
    simp only [E, if_neg hn.ne']
    exact ⟨p.1.2.1, p.1.2.2, ⟨p.1.1, p.2⟩, hv⟩
  have hquad (k : Fin (K + 1)) (t : ℝ) (ht : |t| ≤ b) :
      t ^ 2 / 4 ≤ κ (signal.level k) t := by
    have hh := (abs_le.mp ((hTaylor k).2 t (hmem t ht))).1
    linarith [hcub t ht]
  have hUpper (k : Fin (K + 1)) (u : ℝ) (hu : 4 * |u| ≤ b)
      (t : ℝ) (ht : t ∈ B (signal.level k)) :
      t * u - κ (signal.level k) t ≤ u ^ 2 / 2 + 64 * C * |u| ^ 3 := by
    let θ := signal.level k
    obtain ⟨_, hv, hz, _⟩ := hpar θ (signal.level_mem k)
    have hnon : 0 ≤ u ^ 2 / 2 + 64 * C * |u| ^ 3 := by positivity
    by_cases ht' : |t| ≤ 4 * |u|
    · have hh := (abs_le.mp ((hTaylor k).2 t (hmem t (ht'.trans hu)))).1
      have hp := pow_le_pow_left₀ (abs_nonneg t) ht' 3
      nlinarith [mul_le_mul_of_nonneg_left hp hC.le, sq_nonneg (t-u)]
    · let q : ℝ := if u = 0 then b else 4 * |u|
      have hqb : q ≤ b := by
        by_cases hu0 : u = 0 <;> simp [q, hu0, hu]
      have hqpos : 0 < q := by
        by_cases hu0 : u = 0
        · simpa [q, hu0] using hb
        · simp [q, hu0, abs_pos.mpr hu0]
      have hqu : 4 * |u| ≤ q := by
        by_cases hu0 : u = 0
        · simpa [q, hu0] using hb.le
        · simp [q, hu0]
      by_cases htq : |t| ≤ q
      · have hu0 : u = 0 := by
          by_contra hn
          exact ht' (by simpa [q, hn] using htq)
        have hh := hquad k t (htq.trans hqb)
        rw [hu0]
        simp only [mul_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, abs_zero, add_zero]
        linarith [sq_nonneg t]
      · have htpos : 0 < |t| := lt_trans hqpos (lt_of_not_ge htq)
        let d : ℝ := q / |t|
        have hdpos : 0 < d := div_pos hqpos htpos
        have hdle : d ≤ 1 := (div_le_iff₀ htpos).2 (by linarith [lt_of_not_ge htq])
        have hdabs : |d * t| = q := by
          rw [abs_mul, abs_of_pos hdpos]
          exact div_mul_cancel₀ q htpos.ne'
        have hzero : (0 : ℝ) ∈ B θ := (hTaylor k).1 (hmem 0 (by simpa using hb.le))
        have hcv := hv.2 ht hzero hdpos.le (sub_nonneg.mpr hdle) (show d + (1-d) = 1 by ring)
        have hcv' : κ θ (d*t) ≤ d * κ θ t := by
          simpa [smul_eq_mul, hz] using hcv
        have hdt : (d*t)^2 / 4 ≤ κ θ (d*t) := hquad k _ (hdabs ▸ hqb)
        have hprod : (d*t)*u ≤ q*q/4 := by
          have h₁ : (d*t)*u ≤ |(d*t)*u| := le_abs_self _
          rw [abs_mul, hdabs] at h₁
          nlinarith [mul_le_mul_of_nonneg_left hqu hqpos.le]
        have hsq : (d*t)^2 = q^2 := by rw [← sq_abs (d*t), hdabs]
        have hdu : d * (t * u) ≤ d * κ θ t := by linarith [hprod, hsq]
        have htu : t * u ≤ κ θ t := le_of_mul_le_mul_left hdu hdpos
        exact (sub_nonpos.mpr htu).trans hnon
  have hSQ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x-y| := by
    have h₁ : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y := by
      apply abs_le.mpr
      constructor <;> linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    apply (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).2
    calc
      |Real.sqrt x - Real.sqrt y| ^ 2 ≤
          |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)]
      _ = |x-y| := by
        congr 1
        nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hScore (n : ℕ) (p : T n) (w : Ω)
      (hu : 4 * |S n p.1.2.1 p.1.2.2 w / r n p.1.2.1 p.1.2.2| ≤ b) :
      |f n p w - g n p w| ≤
        Real.sqrt (128 * C * r n p.1.2.1 p.1.2.2 *
          |S n p.1.2.1 p.1.2.2 w / r n p.1.2.1 p.1.2.2| ^ 3) := by
    let k := p.1.1
    let i := p.1.2.1
    let j := p.1.2.2
    let θ := signal.level k
    let R := r n i j
    let u := S n i j w / R
    change 4 * |u| ≤ b at hu
    have hR : 0 < R := by
      change 0 < ((j.val - i.val + 1 : ℕ) : ℝ)
      positivity
    have hij : i ≤ j := p.2.1
    have hcard : ((Finset.Icc i j).card : ℝ) = R := by
      rw [Fin.card_Icc]
      have hv := Fin.le_iff_val_le_val.mp hij
      rw [show j.val + 1 - i.val = j.val - i.val + 1 by omega]
    obtain ⟨hs, _, _, hform⟩ := hpar θ (signal.level_mem k)
    let L (η : ℝ) := ∑ l ∈ Finset.Icc i j, (η * Y n l w - t21Cumulant nu η)
    have hYsum : (∑ l ∈ Finset.Icc i j, Y n l w) = sigma θ * S n i j w + R * mu θ := by
      have hcoord (l : Fin n) (hl : l ∈ Finset.Icc i j) : Y n l w = sigma θ * X n l w + mu θ := by
        obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
        have he := hBlockLevel n k l (hBlockContig n k i l j hil hlj p.2.2.1 p.2.2.2.1)
        change Y n l w = sigma θ * Z (signal.value (t21Time l)) (Y n l w) + mu θ
        rw [he]
        change Y n l w = sigma θ * ((Y n l w - mu θ) / sigma θ) + mu θ
        field_simp
        <;> ring
      calc
        _ = ∑ l ∈ Finset.Icc i j, (sigma θ * X n l w + mu θ) := Finset.sum_congr rfl hcoord
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]
          rfl
    have hL (η : ℝ) : L η = η * (sigma θ * S n i j w + R * mu θ) - R * t21Cumulant nu η := by
      dsimp only [L]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hYsum]
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    have hrepr (t : ℝ) (ht : t ∈ B θ) :
        L (θ + t / sigma θ) - L θ = R * (t*u - κ θ t) := by
      rw [hL, hL, (hform t ht).2.2]
      dsimp only [u]
      field_simp [hs.ne', hR.ne']
      <;> ring
    let lr := t21LocalLR nu (fun l => Y n l w) i j θ
    have hbds : ((R * (u^2/2 - C*|u|^3) : ℝ) : EReal) ≤ lr ∧
        lr ≤ ((R * (u^2/2 + 64*C*|u|^3) : ℝ) : EReal) := by
      change _ ≤ sSup ((fun η => ((L η - L θ : ℝ) : EReal)) '' t21NaturalSpace nu) ∧
          sSup ((fun η => ((L η - L θ : ℝ) : EReal)) '' t21NaturalSpace nu) ≤ _
      constructor
      · have hu' : |u| ≤ b := by linarith [abs_nonneg u]
        have ht := (hTaylor k).1 (hmem u hu')
        refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_sSup ⟨θ + u / sigma θ, ht, rfl⟩)
        rw [hrepr u ht]
        apply mul_le_mul_of_nonneg_left _ hR.le
        have hh := (abs_le.mp ((hTaylor k).2 u (hmem u hu'))).2
        linarith
      · apply sSup_le
        rintro _ ⟨η, hη, rfl⟩
        let t := (η - θ) * sigma θ
        have heq : θ + t / sigma θ = η := by
          dsimp only [t]
          field_simp [hs.ne']
          <;> ring
        have ht : t ∈ B θ := by
          change θ + t / sigma θ ∈ t21NaturalSpace nu
          rwa [heq]
        apply EReal.coe_le_coe_iff.mpr
        rw [← heq, hrepr t ht]
        exact mul_le_mul_of_nonneg_left (hUpper k u hu t ht) hR.le
    have hzero : (0 : EReal) ≤ lr := by
      change _ ≤ sSup ((fun η => ((L η - L θ : ℝ) : EReal)) '' t21NaturalSpace nu)
      exact le_sSup ⟨θ, signal.level_mem k, by simp⟩
    have hfin : (lr.toReal : EReal) = lr := by
      apply EReal.coe_toReal
      · intro he
        have hh := hbds.2
        rw [he] at hh
        exact EReal.coe_ne_top _ (le_antisymm le_top hh)
      · intro he
        rw [he] at hzero
        exact EReal.coe_ne_bot 0 (by rw [EReal.coe_zero]; exact le_antisymm hzero bot_le)
    have hlo : R * (u^2/2 - C*|u|^3) ≤ lr.toReal :=
      EReal.coe_le_coe_iff.mp (hfin.symm ▸ hbds.1)
    have hhi : lr.toReal ≤ R * (u^2/2 + 64*C*|u|^3) :=
      EReal.coe_le_coe_iff.mp (hfin.symm ▸ hbds.2)
    have herr : |2 * lr.toReal - R * u^2| ≤ 128 * C * R * |u|^3 := by
      apply abs_le.mpr
      constructor <;> linarith [show 0 ≤ C * R * |u|^3 by positivity]
    have heq : Real.sqrt (R * u^2) = |S n i j w| / Real.sqrt R := by
      rw [Real.sqrt_mul hR.le, Real.sqrt_sq_eq_abs]
      dsimp only [u]
      rw [abs_div, abs_of_pos hR]
      have hh : Real.sqrt R * Real.sqrt R = R := by
        simpa only [pow_two] using Real.sq_sqrt hR.le
      calc
        Real.sqrt R * (|S n i j w| / R) =
            |S n i j w| * (Real.sqrt R * Real.sqrt R) / (R * Real.sqrt R) := by
          field_simp [(Real.sqrt_pos.mpr hR).ne']
          <;> ring
        _ = |S n i j w| / Real.sqrt R := by
          rw [hh]
          field_simp [hR.ne', (Real.sqrt_pos.mpr hR).ne']
    change |(Real.sqrt (2 * lr.toReal) - penalty n i j) -
      (|S n i j w| / Real.sqrt R - penalty n i j)| ≤ _
    rw [show ∀ x y z : ℝ, (x-z)-(y-z)=x-y by intros; ring, ← heq]
    exact (hSQ _ _ (mul_nonneg (by norm_num) (EReal.toReal_nonneg hzero)) (by positivity)).trans
      (Real.sqrt_le_sqrt herr)
  let δ (n : ℕ) : ℝ := Real.log (n : ℝ) ^ 3 / ((n : ℝ) * c n)
  let e (n : ℕ) : ℝ := Real.sqrt ((8192 * C) * Real.sqrt (δ n))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    convert hcRate using 1
    funext n
    dsimp only [δ]
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    ring
  have hsδ : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hδ.sqrt
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero, Real.sqrt_zero] using (hsδ.const_mul (8192 * C)).sqrt
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have hsmall : ∀ᶠ n : ℕ in atTop, 16 * Real.sqrt (δ n) < b := by
    have hh : Tendsto (fun n => 16 * Real.sqrt (δ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsδ.const_mul 16
    exact hh.eventually_lt_const hb
  have hUniform : ∀ᶠ n : ℕ in atTop, ∀ w ∉ E n, ∀ p : T n,
      |f n p w - g n p w| ≤ e n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog, hsmall] with n hn hLn hbn w hw p
    let i := p.1.2.1
    let j := p.1.2.2
    let R := r n i j
    let L := Real.log (n : ℝ)
    let M := (n : ℝ) * c n
    let u := S n i j w / R
    have hn' : 0 < n := hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hM : 0 < M := mul_pos hnR (hcPos n hn')
    have hMR : M ≤ R := by
      have hh : c n ≤ R / (n : ℝ) := p.2.2.2.2
      simpa [M, mul_comm] using (le_div_iff₀ hnR).mp hh
    have hR := hM.trans_le hMR
    have hL : 0 ≤ L := zero_le_one.trans hLn
    have hu0 : |u| ≤ 4 * (Real.sqrt L / Real.sqrt R) := by
      dsimp only [u]
      rw [abs_div, abs_of_pos hR]
      apply (div_le_iff₀ hR).2
      have hh : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      have hsq : Real.sqrt R * Real.sqrt R = R := by
        simpa only [pow_two] using Real.sq_sqrt hR.le
      have heq : 4 * (Real.sqrt L / Real.sqrt R) * R = 4 * Real.sqrt L * Real.sqrt R := by
        calc
          _ = 4 * (Real.sqrt L / Real.sqrt R) * (Real.sqrt R * Real.sqrt R) := by
            rw [hsq]
          _ = _ := by
            rw [← mul_assoc, mul_assoc (4 : ℝ), div_mul_cancel₀ _ hh]
      rw [heq]
      exact hGood n hn' w hw p
    have hrate : L^3 / R ≤ δ n := div_le_div_of_nonneg_left (by positivity) hM hMR
    have hu : 4 * |u| ≤ b := by
      have hle : L ≤ L^3 := by
        have h₁ := mul_le_mul_of_nonneg_right hLn hL
        have h₂ := mul_le_mul_of_nonneg_right hLn (sq_nonneg L)
        nlinarith only [h₁, h₂]
      have hh : Real.sqrt L / Real.sqrt R ≤ Real.sqrt (δ n) := by
        rw [← Real.sqrt_div hL]
        apply Real.sqrt_le_sqrt
        exact (div_le_div_of_nonneg_right hle hR.le).trans hrate
      linarith only [hu0, hh, hbn]
    have hcubic : R * |u|^3 ≤ 64 * Real.sqrt (δ n) := by
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu0 3) hR.le
      have h₂ : R * (Real.sqrt L / Real.sqrt R)^3 ≤ Real.sqrt (L^3/R) := by
        apply (Real.le_sqrt (by positivity) (by positivity)).2
        have hsL : ((Real.sqrt L)^3)^2 = L^3 := by
          rw [← pow_mul, show (3 : ℕ) * 2 = 2 * 3 by decide, pow_mul, Real.sq_sqrt hL]
        have hsR : ((Real.sqrt R)^3)^2 = R^3 := by
          rw [← pow_mul, show (3 : ℕ) * 2 = 2 * 3 by decide, pow_mul, Real.sq_sqrt hR.le]
        rw [mul_pow, div_pow, div_pow, hsL, hsR]
        apply le_of_eq
        field_simp [hR.ne']
        <;> ring
      have h₃ := Real.sqrt_le_sqrt hrate
      nlinarith only [h₁, h₂, h₃]
    refine (hScore n p w hu).trans (Real.sqrt_le_sqrt ?_)
    change 128 * C * R * |u|^3 ≤ 8192 * C * Real.sqrt (δ n)
    nlinarith only [mul_le_mul_of_nonneg_left hcubic hC.le]
  have hMax (n : ℕ) (w : Ω) (d : ℝ) (hd : 0 ≤ d)
      (h : ∀ p : T n, |f n p w - g n p w| ≤ d) : |A n w - D n w| ≤ d := by
    rw [hArange, hDrange]
    let F : Set ℝ := Set.range (fun p : T n => f n p w)
    let G : Set ℝ := Set.range (fun p : T n => g n p w)
    change |sSup F - sSup G| ≤ d
    by_cases hn : Nonempty (T n)
    · letI : Nonempty (T n) := hn
      have hF : BddAbove F := (Set.finite_range _).bddAbove
      have hG : BddAbove G := (Set.finite_range _).bddAbove
      have h₁ : sSup F ≤ sSup G + d := by
        apply csSup_le (Set.range_nonempty (fun p : T n => f n p w))
        rintro _ ⟨p, rfl⟩
        have hp := le_csSup hG (show g n p w ∈ G from ⟨p, rfl⟩)
        linarith only [hp, (abs_le.mp (h p)).2]
      have h₂ : sSup G ≤ sSup F + d := by
        apply csSup_le (Set.range_nonempty (fun p : T n => g n p w))
        rintro _ ⟨p, rfl⟩
        have hp := le_csSup hF (show f n p w ∈ F from ⟨p, rfl⟩)
        linarith only [hp, (abs_le.mp (h p)).1]
      apply abs_le.mpr
      constructor <;> linarith only [h₁, h₂]
    · have hF : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨p, _⟩ => hn ⟨p⟩)
      have hG : G = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨p, _⟩ => hn ⟨p⟩)
      simpa [hF, hG, Real.sSup_empty] using hd
  apply MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hEreal : Tendsto (fun n => (P : Measure Ω).real (E n)) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).comp hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEreal
  · exact Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  · filter_upwards [hUniform, he.eventually_lt_const hε] with n hU hne
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro w hw
    by_contra hbad
    have hle := hMax n w (e n) (Real.sqrt_nonneg _) (hU w hbad)
    have hwe : ε ≤ |A n w - D n w| := by
      simpa only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] using hw
    exact (not_lt_of_ge (hwe.trans hle)) hne
  /- @proof-region region.target-node.session.b286c8d9a2be1115 end -/

end Statlib.Imported

