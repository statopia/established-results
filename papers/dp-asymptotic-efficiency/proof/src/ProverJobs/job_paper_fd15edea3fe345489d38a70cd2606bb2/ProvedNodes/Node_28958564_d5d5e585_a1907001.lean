import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_2056542537_63210eac_34419b4e
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_889114927_2524d0cc_868e9e12

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2


open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem compact_profile_risk_closure_d5d5e585 : ∀ {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (Kseq : ℕ → Kernel E (Vec m))
    (hProfile : ∀ n : ℕ,
      EndpointConstants.profilePrivateOn (fun x y : E => ‖x - y‖) kappa (Kseq n))
    (g : H → E) (t : H → Vec m) (c : ℝ≥0∞) (hc : c < ⊤)
    (hRisk : ∀ (h : H) (u : ℝ≥0∞), c < u →
      ∀ᶠ n : ℕ in atTop, (∫⁻ z, EndpointConstants.loss W z (t h) ∂(Kseq n (g h))) ≤ u),
    ∃ K : Kernel E (Vec m),
      EndpointConstants.profilePrivateOn (fun x y : E => ‖x - y‖) kappa K ∧
      ∀ h : H, (∫⁻ z, EndpointConstants.loss W z (t h) ∂(K (g h))) ≤ c := by
  /- @proof-region region.target-node.session.49fb1c41d1cffe37 begin -/
  classical
  intro E H _ _ _ _ _ _ m W hW kappa hkappa Kseq hProfile g t c hc hRisk
  let Z := Metric.sphere (0 : Vec (m + 1)) 1
  let e : OnePoint (Vec m) ≃ₜ Z := onePointEquivSphereOfFinrankEq (by simp [Vec])
  let i : Vec m → Z := fun z => e (OnePoint.some z)
  have hi : Continuous i := e.continuous.comp OnePoint.continuous_coe
  let r : Z → Vec m := fun z => OnePoint.elim (e.symm z) 0 id
  have hri (z : Vec m) : r (i z) = z := by
    simp [r, i, OnePoint.elim_some]
  let Q : Vec m → ℝ := fun x => ∑ j : Fin m, x j * (∑ k : Fin m, W j k * x k)
  have hQcont : Continuous Q := by
    have heval (j : Fin m) : Continuous (fun x : Vec m => x j) :=
      PiLp.continuous_apply _ _ j
    unfold Q
    fun_prop
  have hQpos (x : Vec m) (hx : x ≠ 0) : 0 < Q x := by
    have hx' : (fun j : Fin m => x j) ≠ 0 := by
      intro he
      apply hx
      ext j
      exact congrFun he j
    simpa [Q, dotProduct, Matrix.mulVec] using hW.dotProduct_mulVec_pos hx'
  have hQsmul (b : ℝ) (x : Vec m) : Q (b • x) = b ^ 2 * Q x := by
    simp only [Q, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have heq : (∑ k : Fin m, W j k * (b * x k)) = b * (∑ k : Fin m, W j k * x k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq]
    ring
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Vec m, x ∈ Metric.sphere (0 : Vec m) 1 → δ ≤ Q x := by
    by_cases hne : (Metric.sphere (0 : Vec m) 1).Nonempty
    · obtain ⟨x, hx, hxMin⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMinOn hne
        hQcont.continuousOn
      have hx0 : x ≠ 0 := by
        intro he
        simpa [he] using hx
      exact ⟨Q x, hQpos x hx0, fun y hy => hxMin hy⟩
    · exact ⟨1, by norm_num, fun x hx => (hne ⟨x, hx⟩).elim⟩
  have hQbound (x : Vec m) : δ * ‖x‖ ^ 2 ≤ Q x := by
    by_cases hx : x = 0
    · simp [hx, Q]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : Vec m := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : Vec m) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), hn.ne']
    have heq : ‖x‖ • y = x := by
      simp [y, smul_smul, hn.ne']
    calc
      δ * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * Q y := by
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hδle y hy) (sq_nonneg _)
      _ = Q x := by rw [← hQsmul, heq]
  have hcompact (a : Vec m) (u : ℝ≥0∞) (hu : u < ⊤) :
      IsCompact {z : Vec m | EndpointConstants.loss W z a ≤ u} := by
    have heq (z : Vec m) : EndpointConstants.loss W z a = ENNReal.ofReal (Q (z - a)) := by
      rfl
    have hcont : Continuous (fun z => EndpointConstants.loss W z a) := by
      simp only [heq]
      exact ENNReal.continuous_ofReal.comp (hQcont.comp (continuous_id.sub continuous_const))
    refine (ProperSpace.isCompact_closedBall a (max 1 (u.toReal / δ))).of_isClosed_subset
      (isClosed_le hcont continuous_const) ?_
    intro z hz
    have hzu : Q (z - a) ≤ u.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hu.ne).mp
      exact (heq z).symm ▸ hz
    have hle := (hQbound (z - a)).trans hzu
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hz1 : ‖z - a‖ ≤ 1
    · exact hz1.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ hδ).mpr
      have hsq : ‖z - a‖ ≤ ‖z - a‖ ^ 2 := by nlinarith [norm_nonneg (z - a)]
      calc
        ‖z - a‖ * δ = δ * ‖z - a‖ := mul_comm _ _
        _ ≤ δ * ‖z - a‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hδ.le
        _ ≤ u.toReal := hle
  letI : CompactSpace Z := by
    change CompactSpace ↥(Metric.sphere (0 : Vec (m + 1)) 1)
    exact isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Nonempty Z := ⟨e OnePoint.infty⟩
  have hiEmb : MeasurableEmbedding i :=
    (e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).measurableEmbedding
  have hcases (p : Z → Prop) (hpole : p (e OnePoint.infty)) (hs : ∀ z, p (i z)) : ∀ z, p z := by
    intro z
    have hAll : ∀ x : OnePoint (Vec m), p (e x) := OnePoint.forall.mpr ⟨hpole, hs⟩
    simpa only [e.apply_symm_apply] using hAll (e.symm z)
  have hr : Measurable r := by
    intro A hA
    have hset : r ⁻¹' A = i '' A ∪ (if (0 : Vec m) ∈ A then {e OnePoint.infty} else ∅) := by
      ext z
      refine hcases (fun z => z ∈ r ⁻¹' A ↔
        z ∈ i '' A ∪ (if (0 : Vec m) ∈ A then {e OnePoint.infty} else ∅)) ?_ ?_ z
      · have hn : e OnePoint.infty ∉ i '' A := by
          rintro ⟨x, hx, he⟩
          have hx' : OnePoint.some x = OnePoint.infty := e.injective he
          cases hx'
        by_cases h0 : (0 : Vec m) ∈ A <;> simp [r, hn, h0]
      · intro x
        have hn : i x ≠ e OnePoint.infty := by
          intro he
          have hx' : OnePoint.some x = OnePoint.infty := e.injective he
          cases hx'
        by_cases h0 : (0 : Vec m) ∈ A <;> simp [hri, hiEmb.injective.eq_iff, hn, h0]
    rw [hset]
    apply (hiEmb.measurableSet_image.mpr hA).union
    split <;> simp
  have hmap {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
      (P : Kernel E A) (hP : IsMarkovKernel P) (f : A → B) (hf : Measurable f) :
      IsMarkovKernel (P.map f) := by
    constructor
    intro x
    constructor
    rw [Kernel.map_apply P hf, Measure.map_apply hf MeasurableSet.univ]
    simp [(hP.isProbabilityMeasure x).measure_univ]
  let Lseq : ℕ → Kernel E Z := fun n => (Kseq n).map i
  have hLseq (n : ℕ) : IsMarkovKernel (Lseq n) :=
    hmap (Kseq n) (hProfile n).1 i hi.measurable
  have hLprof (n : ℕ) (x y : E) (A : Set Z) (hA : MeasurableSet A) :
      Lseq n x A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) * Lseq n y A +
        ENNReal.ofReal ((1 - kappa) * EndpointConstants.phi kappa ‖x - y‖) := by
    simp only [Lseq, Kernel.map_apply _ hi.measurable, Measure.map_apply hi.measurable hA]
    exact (hProfile n).2 x y (i ⁻¹' A) (hi.measurable hA)
  obtain ⟨s, L, hL, hs, hLp, hweak⟩ :=
    compact_profile_limit_63210eac kappa hkappa Lseq hLseq hLprof
  refine ⟨L.map r, ⟨hmap L hL r hr, ?_⟩, ?_⟩
  · intro x y A hA
    simp only [Kernel.map_apply _ hr, Measure.map_apply hr hA]
    exact hLp x y (r ⁻¹' A) (hr hA)
  · intro h
    let G : Z → ℝ≥0∞ := fun z => OnePoint.elim (e.symm z) ⊤
      (fun x => EndpointConstants.loss W x (t h))
    have hGi (z : Vec m) : G (i z) = EndpointConstants.loss W z (t h) := by
      simp [G, i, OnePoint.elim_some]
    have hGtop : G (e OnePoint.infty) = ⊤ := by simp [G]
    have hG : LowerSemicontinuous G := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro u
      by_cases hu : u = ⊤
      · simp [hu]
      have hu' : u < ⊤ := lt_of_le_of_ne le_top hu
      have heq : G ⁻¹' Set.Iic u = i '' {z | EndpointConstants.loss W z (t h) ≤ u} := by
        ext z
        refine hcases (fun z => z ∈ G ⁻¹' Set.Iic u ↔
          z ∈ i '' {x | EndpointConstants.loss W x (t h) ≤ u}) ?_ ?_ z
        · change G (e OnePoint.infty) ≤ u ↔ _
          rw [hGtop]
          refine iff_of_false (not_le_of_gt hu') ?_
          rintro ⟨x, _, hx⟩
          have hx' : OnePoint.some x = OnePoint.infty := e.injective hx
          cases hx'
        · intro x
          simp [hGi, hiEmb.injective.eq_iff]
      rw [heq]
      exact ((hcompact (t h) u hu').image hi).isClosed
    have hpre (j : ℕ) :
        (∫⁻ z, G z ∂(Lseq (s j) (g h))) =
        (∫⁻ z, EndpointConstants.loss W z (t h) ∂(Kseq (s j) (g h))) := by
      change (∫⁻ z, G z ∂((Kseq (s j)).map i (g h))) = _
      rw [Kernel.lintegral_map _ hi.measurable _ hG.measurable]
      simp only [hGi]
    have hlim := statopia_math_node_889114927_2524d0cc _ _ (hweak (g h)) G hG
    change (∫⁻ z, G z ∂(L (g h))) ≤
      Filter.liminf (fun j => ∫⁻ z, G z ∂(Lseq (s j) (g h))) atTop at hlim
    have hbound : (∫⁻ z, G z ∂(L (g h))) ≤ c := by
      by_contra! hn
      obtain ⟨u, hcu, hu⟩ := exists_between hn
      have hev : ∀ᶠ j : ℕ in atTop, (∫⁻ z, G z ∂(Lseq (s j) (g h))) ≤ u := by
        filter_upwards [hs.tendsto_atTop.eventually (hRisk h u hcu)] with j hj
        simpa only [hpre] using hj
      exact (not_lt_of_ge (hlim.trans (Filter.liminf_le_of_frequently_le hev.frequently))) hu
    have hloss : Measurable (fun z => EndpointConstants.loss W z (t h)) := by
      have heq : (fun z => EndpointConstants.loss W z (t h)) = G ∘ i := by
        funext z
        exact (hGi z).symm
      rw [heq]
      exact hG.measurable.comp hi.measurable
    rw [Kernel.lintegral_map L hr _ hloss]
    refine le_trans (lintegral_mono ?_) hbound
    refine hcases (fun z => EndpointConstants.loss W (r z) (t h) ≤ G z) ?_ ?_
    · change EndpointConstants.loss W (r (e OnePoint.infty)) (t h) ≤ G (e OnePoint.infty)
      rw [hGtop]
      exact le_top
    · intro z
      simp only [hri, hGi, le_refl]
  /- @proof-region region.target-node.session.49fb1c41d1cffe37 end -/

end Statlib.Imported

