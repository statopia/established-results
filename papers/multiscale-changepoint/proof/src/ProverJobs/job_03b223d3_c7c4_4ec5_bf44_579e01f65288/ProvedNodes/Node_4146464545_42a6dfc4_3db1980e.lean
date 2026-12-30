import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_3510249251_a389bf8b_6d0d4fcd
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem brownian_rational_blocks_42a6dfc4 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian (Q : Measure Omega) B)
    (b : ℕ) (hb : 1 ≤ b) (a : Fin (b + 1) → ℝ)
    (haZero : a 0 = 0) (haLast : a (Fin.last b) = 1) (haStrict : StrictMono a),
    let L : Fin b → ℝ≥0 := fun k => (a k.succ - a k.castSucc).toNNReal
    let W : Fin b → ℝ≥0 → Omega → ℝ := fun k u w =>
      (B ((a k.castSucc).toNNReal + L k * u) w - B (a k.castSucc).toNNReal w) /
        Real.sqrt (L k : ℝ)
    let tau : ℚ → ℝ≥0 := fun q => (↑(min (1 : ℚ) (max 0 q)) : ℝ).toNNReal
    let V : Fin b → Omega → (ℚ → ℝ) := fun k w q => W k (tau q) w
    let Vref : Omega → (ℚ → ℝ) := fun w q => B (tau q) w
    (∀ k : Fin b, T21StandardBrownian (Q : Measure Omega) (W k)) ∧
      Measurable Vref ∧
      (∀ k : Fin b, Measurable (V k)) ∧
      iIndepFun V (Q : Measure Omega) ∧
      (∀ k : Fin b, Measure.map (V k) (Q : Measure Omega) =
        Measure.map Vref (Q : Measure Omega)) := by
  /- @proof-region region.target-node.session.32b976c2ebddc42c begin -/
  intro Omega _ Q B hB b hb a haZero haLast haStrict L W tau V Vref
  have hL (k : Fin b) : 0 < L k :=
    Real.toNNReal_pos.mpr (sub_pos.mpr (haStrict Fin.castSucc_lt_succ))
  have htau (q : ℚ) : tau q ≤ 1 := by
    dsimp [tau]
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (by exact_mod_cast (min_le_left (1 : ℚ) (max 0 q)))
  have hscaled (k : Fin b) :=
    ext_brownian_scaling_4e38c0b2 (Q : Measure Omega) B hB
      (a k.castSucc).toNNReal (L k) (hL k)
  have hW (k : Fin b) : T21StandardBrownian (Q : Measure Omega) (W k) :=
    (hscaled k).1
  have hmref : Measurable Vref :=
    measurable_pi_lambda _ (fun q => hB.measurable_eval (tau q))
  have hm (k : Fin b) : Measurable (V k) :=
    measurable_pi_lambda _ (fun q => (hW k).measurable_eval (tau q))
  let proj (x : Set.Icc (0 : ℝ≥0) 1 → ℝ) (q : ℚ) : ℝ :=
    x ⟨tau q, zero_le _, htau q⟩
  have hproj : Measurable proj := measurable_pi_lambda _ (fun q => measurable_pi_apply _)
  have hlaw (k : Fin b) : Measure.map (V k) (Q : Measure Omega) =
      Measure.map Vref (Q : Measure Omega) :=
    ((hscaled k).2.comp hproj).map_eq
  refine ⟨hW, hmref, hm, ?_, hlaw⟩
  let t : Fin (b + 1) → ℝ≥0 := fun i => (a i).toNNReal
  have haNonneg (i : Fin (b + 1)) : 0 ≤ a i := by
    rw [← haZero]
    exact haStrict.monotone (Fin.zero_le i)
  have htcoe (i : Fin (b + 1)) : (t i : ℝ) = a i :=
    Real.coe_toNNReal _ (haNonneg i)
  have ht : StrictMono t := by
    intro i j hij
    change (t i : ℝ) < (t j : ℝ)
    simpa only [htcoe] using haStrict hij
  have htend (k : Fin b) : t k.castSucc + L k = t k.succ := by
    apply Subtype.ext
    change (t k.castSucc : ℝ) + ((L k : ℝ≥0) : ℝ) = (t k.succ : ℝ)
    rw [htcoe, htcoe]
    change a k.castSucc + ((a k.succ - a k.castSucc).toNNReal : ℝ) = a k.succ
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (haStrict.monotone Fin.castSucc_lt_succ.le))]
    ring
  have hu (k : Fin b) (q : ℚ) : t k.castSucc + L k * tau q ∈
      Set.Icc (t k.castSucc) (t k.succ) := by
    constructor
    · exact le_add_of_nonneg_right (zero_le _)
    · rw [← htend k]
      have hmul : L k * tau q ≤ L k * 1 := by gcongr; exact htau q
      rw [mul_one] at hmul
      gcongr
  have hfinite (J : Fin b → Finset ℚ) :
      iIndepFun (fun (k : Fin b) (w : Omega) (q : ↥(J k)) => V k w q.val)
        (Q : Measure Omega) := by
    have hind := brownian_finite_block_increments_a389bf8b Q B hB b t ht
      (fun k => ↥(J k)) (fun _ => inferInstance)
      (fun k q => t k.castSucc + L k * tau q.val) (fun k q => hu k q.val)
    let scale (k : Fin b) (x : ↥(J k) → ℝ) (q : ↥(J k)) :=
      x q / Real.sqrt (L k : ℝ)
    have hscale (k : Fin b) : Measurable (scale k) :=
      measurable_pi_lambda _ (fun q => (measurable_pi_apply q).div_const _)
    exact hind.comp scale hscale
  classical
  let C := measurableCylinders (fun _ : ℚ => ℝ)
  let π (k : Fin b) : Set (Set Omega) := Set.preimage (V k) '' C
  let M (k : Fin b) : MeasurableSpace Omega := MeasurableSpace.comap (V k) MeasurableSpace.pi
  apply (iIndepFun_iff_iIndep _ _ _).mpr
  change iIndep M (Q : Measure Omega)
  apply iIndepSets.iIndep (m := M) (fun k => (hm k).comap_le) π
  · intro k
    exact isPiSystem_measurableCylinders.comap (V k)
  · intro k
    change MeasurableSpace.comap (V k) MeasurableSpace.pi =
      MeasurableSpace.generateFrom (Set.preimage (V k) '' C)
    rw [← generateFrom_measurableCylinders (α := fun _ : ℚ => ℝ)]
    exact MeasurableSpace.comap_generateFrom
  · rw [iIndepSets_iff]
    intro s f hf
    have hex (k : Fin b) : ∃ A : Set (ℚ → ℝ), A ∈ C ∧
        (k ∈ s → (V k) ⁻¹' A = f k) := by
      by_cases hk : k ∈ s
      · obtain ⟨A, hA, heq⟩ := hf k hk
        exact ⟨A, hA, fun _ => heq⟩
      · exact ⟨Set.univ, univ_mem_measurableCylinders _, fun h => (hk h).elim⟩
    choose A hA hpre using hex
    let J (k : Fin b) := measurableCylinders.finset (hA k)
    let D (k : Fin b) : Set (↥(J k) → ℝ) := measurableCylinders.set (hA k)
    have hD (k : Fin b) : MeasurableSet (D k) := measurableCylinders.measurableSet (hA k)
    have heq (k : Fin b) (hk : k ∈ s) :
        (fun (w : Omega) (q : ↥(J k)) => V k w q.val) ⁻¹' D k = f k := by
      rw [← hpre k hk, measurableCylinders.eq_cylinder (hA k)]
      rfl
    have hfac := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hfinite J))
      s (sets := D) (fun k _ => hD k)
    have hinter : (⋂ k ∈ s, (fun (w : Omega) (q : ↥(J k)) => V k w q.val) ⁻¹' D k) =
        ⋂ k ∈ s, f k := by
      ext w
      simp only [Set.mem_iInter]
      exact ⟨fun h k hk => heq k hk ▸ h k hk, fun h k hk => (heq k hk).symm ▸ h k hk⟩
    rw [hinter] at hfac
    refine hfac.trans (Finset.prod_congr rfl ?_)
    intro k hk
    rw [heq k hk]
  /- @proof-region region.target-node.session.32b976c2ebddc42c end -/

end Statlib.Imported

