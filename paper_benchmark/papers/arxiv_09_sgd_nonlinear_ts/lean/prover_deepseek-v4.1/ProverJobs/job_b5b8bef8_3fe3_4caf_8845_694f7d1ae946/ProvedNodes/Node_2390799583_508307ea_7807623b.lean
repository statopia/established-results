import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_613565485_396d7b9d_c07b803a

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem unique_stationary_law_from_weak_contraction_508307ea : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (gradG : Vec d → 𝒳 → Vec d)
    (hgrad_meas : Measurable (fun q : Vec d × 𝒳 => gradG q.1 q.2))
    (γ : ℝ) (hγ : 0 < γ)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate gradG γ x θ - sgdUpdate gradG γ x θ')
        (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (π : Measure (Vec d))
    (hπ : WeakConvergesToMeasure μΩ (fun k => sgdIter gradG γ X 0 k) π)
    (π' : Measure (Vec d))
    (hπ' : IsStationary dataDist gradG γ π'),
    π' = π := by
  /- @proof-region region.target-node.session.fb32e10937cb1607 begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law gradG hgrad_meas
    γ hγ p hp r hr0 hr1 hcontr π hπ π' hπ'
  haveI : IsProbabilityMeasure π' := hπ'.1
  have hIter : ∀ (θ θ' : Vec d) (n : ℕ),
      eLpNorm (fun ω : Ω =>
          sgdIter gradG γ X θ n ω - sgdIter gradG γ X θ' n ω)
        (ENNReal.ofReal p) μΩ
      ≤ ENNReal.ofReal ((r ^ n) * ‖θ - θ'‖) := by
    intro θ θ' n
    exact sgd_iterate_lp_contraction_396d7b9d hd dataDist μΩ X hX_indep hX_meas
      hX_law gradG hgrad_meas γ hγ p hp r hr0 hr1 hcontr θ θ' n
  have hπ_prob : IsProbabilityMeasure π := by
    have hlim := hπ (1 : BoundedContinuousFunction (Vec d) ℝ)
    have hlim' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
        (𝓝 (∫ y, (1 : BoundedContinuousFunction (Vec d) ℝ) y ∂π)) := by
      simpa using hlim
    have hint_one : (∫ y, (1 : BoundedContinuousFunction (Vec d) ℝ) y ∂π) = 1 :=
      tendsto_nhds_unique hlim' tendsto_const_nhds
    have hreal : (π Set.univ).toReal = 1 := by
      simpa using hint_one
    have htop : π Set.univ ≠ ⊤ := by
      intro h
      rw [h] at hreal
      simp at hreal
    refine ⟨?_⟩
    calc
      π Set.univ = ENNReal.ofReal (π Set.univ).toReal := (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal 1 := by rw [hreal]
      _ = 1 := by simp
  have hIter_meas : ∀ (θ : Vec d) (n : ℕ),
      AEMeasurable (fun ω : Ω => sgdIter gradG γ X θ n ω) μΩ := by
    intro θ n
    induction n with
    | zero =>
        simpa [sgdIter, sgdIterFrom] using
          (aemeasurable_const (μ := μΩ) (c := θ))
    | succ n ih =>
        have hupd : Measurable (fun q : Vec d × 𝒳 => sgdUpdate gradG γ q.2 q.1) := by
          simpa [sgdUpdate, sub_eq_add_neg, smul_eq_mul] using
            measurable_fst.sub (measurable_const.smul hgrad_meas)
        have hpair : AEMeasurable
            (fun ω : Ω => (sgdIter gradG γ X θ n ω, X (n + 1) ω)) μΩ :=
          ih.prodMk (hX_meas (n + 1))
        simpa [sgdIter, sgdIterFrom] using hupd.comp_aemeasurable hpair
  have hφInt : ∀ (φ : Vec d → ℝ) (K M : ℝ), 0 ≤ K → 0 ≤ M →
      Continuous φ → (∀ x y : Vec d, |φ x - φ y| ≤ K * ‖x - y‖) →
      (∀ x : Vec d, |φ x| ≤ M) →
      ∀ (y : Vec d) (n : ℕ),
        ∫ ω : Ω,
            |φ (sgdIter gradG γ X y n ω) - φ (sgdIter gradG γ X (0 : Vec d) n ω)|
          ∂μΩ
          ≤ K * (r ^ n * ‖y‖) := by
    intro φ K M hK hM hφcont hφlip hφb y n
    let g : Ω → ℝ := fun ω =>
      |φ (sgdIter gradG γ X y n ω) - φ (sgdIter gradG γ X (0 : Vec d) n ω)|
    have hAy : AEMeasurable (fun ω : Ω => φ (sgdIter gradG γ X y n ω)) μΩ :=
      hφcont.measurable.comp_aemeasurable (hIter_meas y n)
    have hA0 : AEMeasurable
        (fun ω : Ω => φ (sgdIter gradG γ X (0 : Vec d) n ω)) μΩ :=
      hφcont.measurable.comp_aemeasurable (hIter_meas 0 n)
    have hg_aem : AEMeasurable g μΩ :=
      continuous_abs.measurable.comp_aemeasurable (hAy.sub hA0)
    have hg_ae : AEStronglyMeasurable g μΩ := hg_aem.aestronglyMeasurable
    have hmono : eLpNorm g (ENNReal.ofReal p) μΩ
        ≤ eLpNorm
            (fun ω : Ω => K * ‖sgdIter gradG γ X y n ω -
              sgdIter gradG γ X (0 : Vec d) n ω‖)
            (ENNReal.ofReal p) μΩ := by
      apply eLpNorm_mono
      intro ω
      simpa [g, Real.norm_eq_abs, abs_abs, abs_of_nonneg hK,
        abs_of_nonneg (norm_nonneg _)] using
        hφlip (sgdIter gradG γ X y n ω) (sgdIter gradG γ X (0 : Vec d) n ω)
    have hscale : eLpNorm
          (fun ω : Ω => K * ‖sgdIter gradG γ X y n ω -
            sgdIter gradG γ X (0 : Vec d) n ω‖)
          (ENNReal.ofReal p) μΩ
        = ENNReal.ofReal K *
          eLpNorm
            (fun ω : Ω => ‖sgdIter gradG γ X y n ω -
              sgdIter gradG γ X (0 : Vec d) n ω‖)
            (ENNReal.ofReal p) μΩ := by
      simpa [Pi.smul_apply, smul_eq_mul, Real.enorm_eq_ofReal hK] using
        (eLpNorm_const_smul (K : ℝ)
          (fun ω : Ω => ‖sgdIter gradG γ X y n ω -
            sgdIter gradG γ X (0 : Vec d) n ω‖)
          (ENNReal.ofReal p) μΩ)
    have hiter_bound : eLpNorm
          (fun ω : Ω => ‖sgdIter gradG γ X y n ω -
            sgdIter gradG γ X (0 : Vec d) n ω‖)
          (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n * ‖y - (0 : Vec d)‖) := by
      simpa [eLpNorm_norm] using hIter y 0 n
    have hε : eLpNorm g (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (K * (r ^ n * ‖y‖)) := by
      have hRy : r ^ n * ‖y - (0 : Vec d)‖ = r ^ n * ‖y‖ := by simp
      have hstep := hmono.trans (Eq.le hscale)
      have hstep2 : ENNReal.ofReal K *
            eLpNorm
              (fun ω : Ω => ‖sgdIter gradG γ X y n ω -
                sgdIter gradG γ X (0 : Vec d) n ω‖)
              (ENNReal.ofReal p) μΩ
          ≤ ENNReal.ofReal K * ENNReal.ofReal (r ^ n * ‖y‖) := by
        apply mul_le_mul_left'
        simpa [hRy] using hiter_bound
      have hmul : ENNReal.ofReal K * ENNReal.ofReal (r ^ n * ‖y‖)
          = ENNReal.ofReal (K * (r ^ n * ‖y‖)) := by
        rw [← ENNReal.ofReal_mul hK]
      exact hstep.trans (hstep2.trans (le_of_eq hmul))
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hε1 : eLpNorm g (1 : ENNReal) μΩ
        ≤ ENNReal.ofReal (K * (r ^ n * ‖y‖)) :=
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := μΩ) (f := g) hp1 hg_ae).trans hε
    have hbound : ∀ᵐ ω : Ω ∂μΩ, ‖g ω‖ ≤ 2 * M := by
      filter_upwards with ω
      have h1 := hφb (sgdIter gradG γ X y n ω)
      have h2 := hφb (sgdIter gradG γ X (0 : Vec d) n ω)
      have htri : |φ (sgdIter gradG γ X y n ω) -
          φ (sgdIter gradG γ X (0 : Vec d) n ω)|
          ≤ |φ (sgdIter gradG γ X y n ω)| +
            |φ (sgdIter gradG γ X (0 : Vec d) n ω)| := abs_sub _ _
      simpa [g, Real.norm_eq_abs, abs_abs] using (htri.trans (by linarith))
    have hmem1 : MemLp g (1 : ENNReal) μΩ :=
      MemLp.of_bound hg_ae (2 * M) hbound
    have hrep : eLpNorm g (1 : ENNReal) μΩ
        = ENNReal.ofReal (∫ ω : Ω, g ω ∂μΩ) := by
      have h := hmem1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
      simpa [g, Real.rpow_one, Real.norm_eq_abs, abs_abs] using h
    have hreal_enorm : ENNReal.ofReal (∫ ω : Ω, g ω ∂μΩ)
        ≤ ENNReal.ofReal (K * (r ^ n * ‖y‖)) := by
      simpa [hrep] using hε1
    have hKR_nonneg : 0 ≤ K * (r ^ n * ‖y‖) := by
      exact mul_nonneg hK (mul_nonneg (pow_nonneg hr0 n) (norm_nonneg y))
    have hreal : (∫ ω : Ω, g ω ∂μΩ) ≤ K * (r ^ n * ‖y‖) :=
      (ENNReal.ofReal_le_ofReal_iff hKR_nonneg).mp hreal_enorm
    simpa [g] using hreal
  let Y : ℕ → Ω → 𝒳 := fun k => Classical.choose (hX_meas k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k =>
    (Classical.choose_spec (hX_meas k)).1
  have hYX : ∀ k, X k =ᵐ[μΩ] Y k := fun k =>
    (Classical.choose_spec (hX_meas k)).2
  have hY_indep : iIndepFun Y μΩ := iIndepFun.congr hYX hX_indep
  have hY_law : ∀ k, Measure.map (Y k) μΩ = dataDist := by
    intro k
    rw [← hX_law k]
    exact Measure.map_congr (hYX k).symm
  let iterFin : (m : ℕ) → Vec d → (Fin m → 𝒳) → Vec d :=
    fun m =>
      Nat.rec
        (motive := fun m => Vec d → (Fin m → 𝒳) → Vec d)
        (fun θ _ => θ)
        (fun m rec θ xs =>
          sgdUpdate gradG γ (xs (Fin.last m))
            (rec θ (fun i : Fin m => xs i.castSucc)))
        m
  have hIterFin_meas : ∀ m : ℕ,
      Measurable (fun p : Vec d × (Fin m → 𝒳) => iterFin m p.1 p.2) := by
    intro m
    induction m with
    | zero =>
        simpa [iterFin] using measurable_fst
    | succ m ih =>
        have hupd : Measurable (fun q : Vec d × 𝒳 => sgdUpdate gradG γ q.2 q.1) := by
          simpa [sgdUpdate, sub_eq_add_neg, smul_eq_mul] using
            measurable_fst.sub (measurable_const.smul hgrad_meas)
        have htuples : Measurable
            (fun p : Vec d × (Fin (m + 1) → 𝒳) =>
              (p.1, fun i : Fin m => p.2 i.castSucc)) := by
          refine measurable_fst.prodMk ?_
          rw [measurable_pi_iff]
          intro i
          exact (measurable_pi_apply i.castSucc).comp measurable_snd
        have hprev : Measurable
            (fun p : Vec d × (Fin (m + 1) → 𝒳) =>
              iterFin m p.1 (fun i : Fin m => p.2 i.castSucc)) :=
          ih.comp htuples
        have hlast : Measurable
            (fun p : Vec d × (Fin (m + 1) → 𝒳) => p.2 (Fin.last m)) :=
          (measurable_pi_apply (Fin.last m)).comp measurable_snd
        have hpair : Measurable
            (fun p : Vec d × (Fin (m + 1) → 𝒳) =>
              (iterFin m p.1 (fun i : Fin m => p.2 i.castSucc), p.2 (Fin.last m))) :=
          hprev.prodMk hlast
        simpa [iterFin] using hupd.comp hpair
  let TupY : (n : ℕ) → Ω → (Fin n → 𝒳) := fun n ω i => Y (i.1 + 1) ω
  have hTupY_meas : ∀ n : ℕ, Measurable (TupY n) := by
    intro n
    rw [measurable_pi_iff]
    intro i
    exact hY_meas (i.1 + 1)
  have hIterFin_Y : ∀ (n : ℕ) (θ : Vec d) (ω : Ω),
      iterFin n θ (TupY n ω) = sgdIter gradG γ Y θ n ω := by
    intro n
    induction n with
    | zero =>
        intro θ ω
        simp [iterFin, sgdIter, sgdIterFrom]
    | succ n ih =>
        intro θ ω
        have hstep : iterFin (n + 1) θ (TupY (n + 1) ω)
            = sgdUpdate gradG γ (Y (n + 1) ω)
                (iterFin n θ (TupY n ω)) := by
          simp [iterFin, TupY, Fin.last]
        rw [hstep]
        simp [sgdIter, sgdIterFrom, ih θ ω]
  have hTup_indep : ∀ n : ℕ,
      IndepFun (TupY n) (fun ω : Ω => Y (n + 1) ω) μΩ := by
    intro n
    have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp [Finset.mem_Icc] at ha hb
      omega
    have hfam := hY_indep.indepFun_finset (Finset.Icc 1 n) ({n + 1} : Finset ℕ)
      hdisj hY_meas
    let φS : ((i : {i // i ∈ Finset.Icc 1 n}) → 𝒳) → (Fin n → 𝒳) :=
      fun v i => v ⟨i.1 + 1, by simp [Finset.mem_Icc]⟩
    let φT : ((j : {j // j ∈ ({n + 1} : Finset ℕ)}) → 𝒳) → 𝒳 :=
      fun v => v ⟨n + 1, by simp⟩
    have hφS : Measurable φS := by
      rw [measurable_pi_iff]
      intro i
      exact measurable_pi_apply _
    have hφT : Measurable φT := measurable_pi_apply _
    have hcomp := hfam.comp hφS hφT
    simpa [TupY, φS, φT, Function.comp_def] using hcomp
  let ZY : ℕ → Vec d × Ω → Vec d :=
    fun n q => iterFin n q.1 (TupY n q.2)
  have hZY_meas : ∀ n : ℕ, Measurable (ZY n) := by
    intro n
    have htuple : Measurable (fun q : Vec d × Ω => (q.1, TupY n q.2)) :=
      measurable_fst.prodMk ((hTupY_meas n).comp measurable_snd)
    exact (hIterFin_meas n).comp htuple
  have hZY : ∀ n : ℕ, Measure.map (ZY n) (π'.prod μΩ) = π' := by
    intro n
    induction n with
    | zero =>
        have hfst : ZY 0 = Prod.fst := by
          funext q
          simp [ZY, iterFin]
        rw [hfst, Measure.map_fst_prod]
        simp
    | succ n ih =>
        let PairNextY : Ω → (Fin n → 𝒳) × 𝒳 :=
          fun ω => (TupY n ω, Y (n + 1) ω)
        have hPairNextY_meas : Measurable PairNextY :=
          (hTupY_meas n).prodMk (hY_meas (n + 1))
        have hpair_ind :
            Measure.map PairNextY μΩ =
              (Measure.map (TupY n) μΩ).prod
                (Measure.map (fun ω : Ω => Y (n + 1) ω) μΩ) := by
          simpa [PairNextY] using
            (indepFun_iff_map_prod_eq_prod_map_map (μ := μΩ)
              (hTupY_meas n).aemeasurable (hY_meas (n + 1)).aemeasurable).mp
                (hTup_indep n)
        have hpair_law : Measure.map PairNextY μΩ =
            (Measure.map (TupY n) μΩ).prod dataDist := by
          simpa [hY_law (n + 1)] using hpair_ind
        have hF_meas : Measurable
            (fun q : Vec d × Ω => (q.1, PairNextY q.2)) :=
          measurable_fst.prodMk (hPairNextY_meas.comp measurable_snd)
        have hF_map :
            Measure.map (fun q : Vec d × Ω => (q.1, PairNextY q.2))
                (π'.prod μΩ)
              = π'.prod (Measure.map PairNextY μΩ) := by
          have h := Measure.map_prod_map π' μΩ measurable_id hPairNextY_meas
          simpa [Prod.map, Measure.map_id] using h.symm
        let H : Vec d × ((Fin n → 𝒳) × 𝒳) → Vec d × 𝒳 :=
          fun p => (iterFin n p.1 p.2.1, p.2.2)
        have hH_meas : Measurable H := by
          have h1 : Measurable
              (fun p : Vec d × ((Fin n → 𝒳) × 𝒳) => iterFin n p.1 p.2.1) :=
            (hIterFin_meas n).comp
              (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          have h2 : Measurable
              (fun p : Vec d × ((Fin n → 𝒳) × 𝒳) => p.2.2) :=
            measurable_snd.comp measurable_snd
          simpa [H] using h1.prodMk h2
        have hmapQ :
            Measure.map (fun q : Vec d × Ω => (ZY n q, Y (n + 1) q.2))
                (π'.prod μΩ)
              = Measure.map H
                  (π'.prod ((Measure.map (TupY n) μΩ).prod dataDist)) := by
          rw [show (fun q : Vec d × Ω => (ZY n q, Y (n + 1) q.2)) =
              H ∘ (fun q : Vec d × Ω => (q.1, PairNextY q.2)) by
                funext q
                simp [H, PairNextY, ZY]]
          rw [← Measure.map_map hH_meas hF_meas]
          rw [hF_map, hpair_law]
        let μb : Measure (Fin n → 𝒳) := Measure.map (TupY n) μΩ
        have hprodAssoc :=
          Measure.prodAssoc_prod (μ := π') (ν := μb) (τ := dataDist)
        let K : Vec d × (Fin n → 𝒳) → Vec d :=
          fun p => iterFin n p.1 p.2
        have hK_meas : Measurable K := hIterFin_meas n
        have hK_map : Measure.map K (π'.prod μb) = π' := by
          have hdist : π'.prod μb =
              Measure.map (Prod.map id (TupY n)) (π'.prod μΩ) := by
            have h := Measure.map_prod_map π' μΩ measurable_id (hTupY_meas n)
            simpa [μb, Prod.map, Measure.map_id] using h
          calc
            Measure.map K (π'.prod μb)
              = Measure.map K
                  (Measure.map (Prod.map id (TupY n)) (π'.prod μΩ)) := by
                    rw [hdist]
            _ = Measure.map (K ∘ Prod.map id (TupY n)) (π'.prod μΩ) := by
                  rw [Measure.map_map hK_meas
                    (Measurable.prodMap measurable_id (hTupY_meas n))]
            _ = Measure.map (ZY n) (π'.prod μΩ) := by
                  rfl
            _ = π' := ih
        have hHEval :
            Measure.map H (π'.prod (μb.prod dataDist)) =
              π'.prod dataDist := by
          rw [← hprodAssoc]
          rw [Measure.map_map hH_meas
            (MeasurableEquiv.measurable MeasurableEquiv.prodAssoc)]
          have hHK :
              (H ∘ (MeasurableEquiv.prodAssoc :
                  (Vec d × (Fin n → 𝒳)) × 𝒳 → Vec d × ((Fin n → 𝒳) × 𝒳))) =
                Prod.map K id := by
            funext p
            rcases p with ⟨⟨θ, xs⟩, c⟩
            simp [H, K, Prod.map, MeasurableEquiv.prodAssoc]
          rw [hHK]
          rw [← Measure.map_prod_map (π'.prod μb) dataDist hK_meas measurable_id]
          simp [hK_map]
        have hQlaw :
            Measure.map (fun q : Vec d × Ω => (ZY n q, Y (n + 1) q.2))
                (π'.prod μΩ)
              = π'.prod dataDist := hmapQ.trans hHEval
        let U : Vec d × 𝒳 → Vec d := fun p => sgdUpdate gradG γ p.2 p.1
        have hU_meas : Measurable U := by
          simpa [U, sgdUpdate, sub_eq_add_neg, smul_eq_mul] using
            measurable_fst.sub (measurable_const.smul hgrad_meas)
        have hQ_meas : Measurable
            (fun q : Vec d × Ω => (ZY n q, Y (n + 1) q.2)) :=
          (hZY_meas n).prodMk ((hY_meas (n + 1)).comp measurable_snd)
        rw [show ZY (n + 1) =
            U ∘ (fun q : Vec d × Ω => (ZY n q, Y (n + 1) q.2)) by
              funext q
              simp [ZY, U, iterFin, TupY, Fin.last]]
        rw [← Measure.map_map hU_meas hQ_meas]
        rw [hQlaw]
        change pushForwardStep dataDist gradG γ π' = π'
        exact hπ'.2
  have hIterYX : ∀ (θ : Vec d) (n : ℕ),
      (fun ω : Ω => sgdIter gradG γ Y θ n ω) =ᵐ[μΩ]
        (fun ω : Ω => sgdIter gradG γ X θ n ω) := by
    intro θ n
    induction n with
    | zero =>
        simp [sgdIter, sgdIterFrom]
    | succ n ih =>
        filter_upwards [ih, hYX (n + 1)] with ω hprev hx
        have hprev' : sgdIterFrom gradG γ Y (fun _ : Ω => θ) n ω =
            sgdIterFrom gradG γ X (fun _ : Ω => θ) n ω := by
          simpa [sgdIter] using hprev
        simp [sgdIter, sgdIterFrom, hx, hprev']
  have hYiter_meas : ∀ (θ : Vec d) (n : ℕ),
      Measurable (fun ω : Ω => sgdIter gradG γ Y θ n ω) := by
    intro θ n
    have hcomp : Measurable (fun ω : Ω => iterFin n θ (TupY n ω)) :=
      (hIterFin_meas n).comp (measurable_const.prodMk (hTupY_meas n))
    convert hcomp using 1
    funext ω
    exact (hIterFin_Y n θ ω).symm
  have hφIntY : ∀ (φ : Vec d → ℝ) (K M : ℝ), 0 ≤ K → 0 ≤ M →
      Continuous φ → (∀ x y : Vec d, |φ x - φ y| ≤ K * ‖x - y‖) →
      (∀ x : Vec d, |φ x| ≤ M) →
      ∀ (y : Vec d) (n : ℕ),
        ∫ ω : Ω,
            |φ (sgdIter gradG γ Y y n ω) - φ (sgdIter gradG γ Y (0 : Vec d) n ω)|
          ∂μΩ
          ≤ K * (r ^ n * ‖y‖) := by
    intro φ K M hK hM hφcont hφlip hφb y n
    have hy : (fun ω : Ω => φ (sgdIter gradG γ Y y n ω)) =ᵐ[μΩ]
        (fun ω : Ω => φ (sgdIter gradG γ X y n ω)) := by
      filter_upwards [hIterYX y n] with ω h
      rw [h]
    have hz : (fun ω : Ω => φ (sgdIter gradG γ Y (0 : Vec d) n ω)) =ᵐ[μΩ]
        (fun ω : Ω => φ (sgdIter gradG γ X (0 : Vec d) n ω)) := by
      filter_upwards [hIterYX (0 : Vec d) n] with ω h
      rw [h]
    have hdiff :
        (fun ω : Ω => |φ (sgdIter gradG γ Y y n ω) -
          φ (sgdIter gradG γ Y (0 : Vec d) n ω)|) =ᵐ[μΩ]
        (fun ω : Ω => |φ (sgdIter gradG γ X y n ω) -
          φ (sgdIter gradG γ X (0 : Vec d) n ω)|) := by
      filter_upwards [hy, hz] with ω h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hdiff]
    exact hφInt φ K M hK hM hφcont hφlip hφb y n
  have hStatInt : ∀ (φ : Vec d → ℝ), Continuous φ → ∀ n : ℕ,
      ∫ q : Vec d × Ω, φ (ZY n q) ∂(π'.prod μΩ) = ∫ y, φ y ∂π' := by
    intro φ hφ n
    have hφ_aesm : AEStronglyMeasurable φ (Measure.map (ZY n) (π'.prod μΩ)) :=
      hφ.measurable.aestronglyMeasurable
    calc
      ∫ q : Vec d × Ω, φ (ZY n q) ∂(π'.prod μΩ)
        = ∫ y, φ y ∂Measure.map (ZY n) (π'.prod μΩ) :=
            (MeasureTheory.integral_map (hZY_meas n).aemeasurable hφ_aesm).symm
      _ = ∫ y, φ y ∂π' := by rw [hZY n]
  have hCompareBCF : ∀ (f : BoundedContinuousFunction (Vec d) ℝ) (K M : ℝ),
      0 ≤ K → 0 ≤ M →
      (∀ x y : Vec d, |f x - f y| ≤ K * ‖x - y‖) →
      (∀ x : Vec d, |f x| ≤ M) →
      ∫ y, f y ∂π' = ∫ y, f y ∂π := by
    intro f K M hK hM hfLip hfBound
    have hf_cont : Continuous f := f.continuous
    have hbound_nR : ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
        |(∫ y, f y ∂π') -
            ∫ ω, f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ|
          ≤ K * (r ^ n * R) +
            (2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal := by
      intro n R hR
      let F : Vec d × Ω → ℝ := fun q =>
        |f (ZY n q) - f (sgdIter gradG γ Y (0 : Vec d) n q.2)|
      have hA_meas : Measurable (fun q : Vec d × Ω => f (ZY n q)) :=
        hf_cont.measurable.comp (hZY_meas n)
      have hB_meas : Measurable
          (fun q : Vec d × Ω => f (sgdIter gradG γ Y (0 : Vec d) n q.2)) :=
        hf_cont.measurable.comp ((hYiter_meas 0 n).comp measurable_snd)
      have hF_meas : Measurable F :=
        continuous_abs.measurable.comp (hA_meas.sub hB_meas)
      have hF_bound : ∀ q : Vec d × Ω, ‖F q‖ ≤ 2 * M := by
        intro q
        have h1 := hfBound (ZY n q)
        have h2 := hfBound (sgdIter gradG γ Y (0 : Vec d) n q.2)
        have htri : |f (ZY n q) -
            f (sgdIter gradG γ Y (0 : Vec d) n q.2)|
            ≤ |f (ZY n q)| +
              |f (sgdIter gradG γ Y (0 : Vec d) n q.2)| := abs_sub _ _
        have hnonneg : 0 ≤ F q := abs_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact htri.trans (by linarith)
      have hF_int : Integrable F (π'.prod μΩ) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable (2 * M)
          (ae_of_all _ hF_bound)
      have hA_int : Integrable (fun q : Vec d × Ω => f (ZY n q)) (π'.prod μΩ) :=
        Integrable.of_bound hA_meas.aestronglyMeasurable M
          (ae_of_all _ fun q => by
            simpa [Real.norm_eq_abs] using hfBound (ZY n q))
      have hB_int : Integrable
          (fun q : Vec d × Ω => f (sgdIter gradG γ Y (0 : Vec d) n q.2))
          (π'.prod μΩ) :=
        Integrable.of_bound hB_meas.aestronglyMeasurable M
          (ae_of_all _ fun q => by
            simpa [Real.norm_eq_abs] using
              hfBound (sgdIter gradG γ Y (0 : Vec d) n q.2))
      have hmap_snd : Measure.map Prod.snd (π'.prod μΩ) = μΩ := by
        simpa using (Measure.map_snd_prod (μ := π') (ν := μΩ))
      have hB_aesm_map : AEStronglyMeasurable
          (fun ω : Ω => f (sgdIter gradG γ Y (0 : Vec d) n ω))
          (Measure.map Prod.snd (π'.prod μΩ)) := by
        rw [hmap_snd]
        exact (hf_cont.measurable.comp (hYiter_meas 0 n)).aestronglyMeasurable
      have hintegral_snd :
          (∫ ω : Ω, f (sgdIter gradG γ Y (0 : Vec d) n ω) ∂μΩ)
            = ∫ q : Vec d × Ω,
                f (sgdIter gradG γ Y (0 : Vec d) n q.2)
              ∂(π'.prod μΩ) := by
        have h := MeasureTheory.integral_map (μ := π'.prod μΩ) (φ := Prod.snd)
          measurable_snd.aemeasurable hB_aesm_map
        simpa [hmap_snd] using h
      have hJX_eq_JY :
          (∫ ω : Ω, f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ)
            = ∫ ω : Ω, f (sgdIter gradG γ Y (0 : Vec d) n ω) ∂μΩ := by
        have hAE :
            (fun ω : Ω => f (sgdIter gradG γ Y (0 : Vec d) n ω)) =ᵐ[μΩ]
              (fun ω : Ω => f (sgdIter gradG γ X (0 : Vec d) n ω)) := by
          filter_upwards [hIterYX (0 : Vec d) n] with ω h
          rw [h]
        exact (integral_congr_ae hAE).symm
      have hdiff_integral :
          (∫ y, f y ∂π') -
              (∫ ω : Ω,
                f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ)
            = ∫ q : Vec d × Ω,
                (f (ZY n q) -
                  f (sgdIter gradG γ Y (0 : Vec d) n q.2))
              ∂(π'.prod μΩ) := by
        have hstat : (∫ y, f y ∂π') =
            ∫ q : Vec d × Ω, f (ZY n q) ∂(π'.prod μΩ) :=
          (hStatInt f hf_cont n).symm
        rw [hJX_eq_JY, hstat, hintegral_snd]
        exact (MeasureTheory.integral_sub hA_int hB_int).symm
      have habs_le_F :
          |(∫ y, f y ∂π') -
              (∫ ω : Ω,
                f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ)|
            ≤ ∫ q : Vec d × Ω, F q ∂(π'.prod μΩ) := by
        rw [hdiff_integral]
        simpa [F, Real.norm_eq_abs] using
          (MeasureTheory.norm_integral_le_integral_norm
            (μ := π'.prod μΩ)
            (fun q : Vec d × Ω =>
              f (ZY n q) -
                f (sgdIter gradG γ Y (0 : Vec d) n q.2)))
      have hFubini : (∫ q : Vec d × Ω, F q ∂(π'.prod μΩ)) =
          ∫ y : Vec d, ∫ ω : Ω, F (y, ω) ∂μΩ ∂π' :=
        MeasureTheory.integral_prod F hF_int
      have hInner_rewrite :
          (fun y : Vec d => ∫ ω : Ω, F (y, ω) ∂μΩ) =
            fun y : Vec d => ∫ ω : Ω,
              |f (sgdIter gradG γ Y y n ω) -
                f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ := by
        funext y
        apply integral_congr_ae
        filter_upwards with ω
        simp [F, ZY, hIterFin_Y n y ω]
      have hInner_int : Integrable
          (fun y : Vec d => ∫ ω : Ω,
            |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ) π' := by
        have h := hF_int.integral_prod_left
        rwa [hInner_rewrite] at h
      let C : ℝ := K * (r ^ n * R)
      let D : ℝ := 2 * M
      let S : Set (Vec d) := {y | R < ‖y‖}
      have hC_nonneg : 0 ≤ C := by
        exact mul_nonneg hK (mul_nonneg (pow_nonneg hr0 n) hR)
      have hD_nonneg : 0 ≤ D := by
        dsimp [D]
        linarith
      have hS_meas : MeasurableSet S :=
        measurableSet_lt measurable_const continuous_norm.measurable
      let H : Vec d → ℝ :=
        fun y => C + D * S.indicator (fun _ : Vec d => (1 : ℝ)) y
      have hH_meas : Measurable H := by
        have hind : Measurable (S.indicator (fun _ : Vec d => (1 : ℝ))) :=
          measurable_const.indicator hS_meas
        exact measurable_const.add (measurable_const.mul hind)
      have hH_bound : ∀ y : Vec d, ‖H y‖ ≤ C + D := by
        intro y
        have hCD_nonneg : 0 ≤ C + D := add_nonneg hC_nonneg hD_nonneg
        by_cases hy : y ∈ S
        · have hHy : H y = C + D := by simp [H, hy, C, D]
          rw [hHy, Real.norm_eq_abs, abs_of_nonneg hCD_nonneg]
        · have hHy : H y = C := by simp [H, hy]
          rw [hHy, Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
          exact le_add_of_nonneg_right hD_nonneg
      have hH_int : Integrable H π' :=
        Integrable.of_bound hH_meas.aestronglyMeasurable (C + D)
          (ae_of_all _ hH_bound)
      have hint_le_twoM : ∀ y : Vec d,
          (∫ ω : Ω,
            |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ) ≤ D := by
        intro y
        have hint_meas : AEStronglyMeasurable
            (fun ω : Ω => |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)|) μΩ :=
          (continuous_abs.measurable.comp
            ((hf_cont.measurable.comp (hYiter_meas y n)).sub
              (hf_cont.measurable.comp (hYiter_meas 0 n)))).aestronglyMeasurable
        have hint_bd : ∀ ω : Ω,
            ‖abs (f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω))‖ ≤ 2 * M := by
          intro ω
          have h1 := hfBound (sgdIter gradG γ Y y n ω)
          have h2 := hfBound (sgdIter gradG γ Y (0 : Vec d) n ω)
          have htri : |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)|
              ≤ |f (sgdIter gradG γ Y y n ω)| +
                |f (sgdIter gradG γ Y (0 : Vec d) n ω)| := abs_sub _ _
          rw [Real.norm_eq_abs, abs_abs]
          exact htri.trans (by linarith)
        have hint_int : Integrable
            (fun ω : Ω => |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)|) μΩ :=
          Integrable.of_bound hint_meas (2 * M) (ae_of_all _ hint_bd)
        calc
          (∫ ω : Ω,
            |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ)
            ≤ ∫ _ : Ω, (2 * M) ∂μΩ :=
                MeasureTheory.integral_mono hint_int (integrable_const (2 * M))
                  (fun ω => by
                    have h1 := hfBound (sgdIter gradG γ Y y n ω)
                    have h2 := hfBound (sgdIter gradG γ Y (0 : Vec d) n ω)
                    exact (abs_sub _ _).trans (by linarith))
          _ = D := by simp [D]
      have hinner_le_H : ∀ y : Vec d,
          (∫ ω : Ω,
            |f (sgdIter gradG γ Y y n ω) -
              f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ) ≤ H y := by
        intro y
        by_cases hy : y ∈ S
        · have hHy : H y = C + D := by simp [H, hy, C, D]
          rw [hHy]
          exact (hint_le_twoM y).trans (le_add_of_nonneg_left hC_nonneg)
        · have hnot : ¬ R < ‖y‖ := hy
          have hyR : ‖y‖ ≤ R := le_of_not_gt hnot
          have hle : (∫ ω : Ω,
              |f (sgdIter gradG γ Y y n ω) -
                f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ)
              ≤ K * (r ^ n * ‖y‖) :=
            hφIntY f K M hK hM hf_cont hfLip hfBound y n
          have hRy : r ^ n * ‖y‖ ≤ r ^ n * R :=
            mul_le_mul_of_nonneg_left hyR (pow_nonneg hr0 n)
          have hleC : K * (r ^ n * ‖y‖) ≤ C :=
            mul_le_mul_of_nonneg_left hRy hK
          have hHy : H y = C := by simp [H, hy]
          rw [hHy]
          exact hle.trans hleC
      have hH_integral : (∫ y : Vec d, H y ∂π') =
          C + D * (π' S).toReal := by
        have hconst_int : Integrable (fun _ : Vec d => C) π' :=
          integrable_const C
        have hind_meas : Measurable
            (S.indicator (fun _ : Vec d => (1 : ℝ))) :=
          measurable_const.indicator hS_meas
        have hind_bound : ∀ y : Vec d,
            ‖S.indicator (fun _ : Vec d => (1 : ℝ)) y‖ ≤ 1 := by
          intro y
          by_cases hy : y ∈ S <;> simp [hy, Real.norm_eq_abs]
        have hDind_meas : Measurable
            (fun y : Vec d =>
              D * S.indicator (fun _ : Vec d => (1 : ℝ)) y) :=
          measurable_const.mul hind_meas
        have hDind_int : Integrable
            (fun y : Vec d =>
              D * S.indicator (fun _ : Vec d => (1 : ℝ)) y) π' :=
          Integrable.of_bound hDind_meas.aestronglyMeasurable (D + 1)
            (ae_of_all _ fun y => by
              have hind_nonneg : 0 ≤
                  S.indicator (fun _ : Vec d => (1 : ℝ)) y := by
                by_cases hy : y ∈ S <;> simp [hy]
              have hDind_nonneg : 0 ≤
                  D * S.indicator (fun _ : Vec d => (1 : ℝ)) y :=
                mul_nonneg hD_nonneg hind_nonneg
              have hb' : S.indicator (fun _ : Vec d => (1 : ℝ)) y ≤ 1 := by
                by_cases hy : y ∈ S <;> simp [hy]
              have hmul : D * S.indicator (fun _ : Vec d => (1 : ℝ)) y ≤ D := by
                simpa using mul_le_mul_of_nonneg_left hb' hD_nonneg
              rw [Real.norm_eq_abs, abs_of_nonneg hDind_nonneg]
              linarith)
        have hconst_eval : (∫ _ : Vec d, C ∂π') = C := by
          simp
        have hind_eval :
            (∫ y : Vec d,
              S.indicator (fun _ : Vec d => (1 : ℝ)) y ∂π')
              = (π' S).toReal := by
          exact (Statlib.HypothesisTesting.measure_eq_integral_indicator
            (μ := π') hS_meas).symm
        dsimp [H]
        rw [MeasureTheory.integral_add hconst_int hDind_int]
        rw [hconst_eval, MeasureTheory.integral_const_mul, hind_eval]
      calc
        |(∫ y, f y ∂π') -
            ∫ ω, f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ|
          ≤ ∫ q : Vec d × Ω, F q ∂(π'.prod μΩ) := habs_le_F
        _ = ∫ y : Vec d, ∫ ω : Ω, F (y, ω) ∂μΩ ∂π' := hFubini
        _ = ∫ y : Vec d, ∫ ω : Ω,
              |f (sgdIter gradG γ Y y n ω) -
                f (sgdIter gradG γ Y (0 : Vec d) n ω)| ∂μΩ ∂π' := by
              rw [hInner_rewrite]
        _ ≤ ∫ y : Vec d, H y ∂π' :=
              MeasureTheory.integral_mono hInner_int hH_int hinner_le_H
        _ = C + D * (π' S).toReal := hH_integral
        _ = K * (r ^ n * R) +
              (2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal := by rfl
    have habsr : |r| < 1 := by
      simpa [abs_of_nonneg hr0] using hr1
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habsr
    have hR_bound : ∀ (R : ℝ), 0 ≤ R →
        |(∫ y, f y ∂π') - ∫ y, f y ∂π|
          ≤ (2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal := by
      intro R hR
      have hleft : Tendsto
          (fun n : ℕ =>
            |(∫ y, f y ∂π') -
              ∫ ω, f (sgdIter gradG γ X (0 : Vec d) n ω) ∂μΩ|)
          atTop
          (𝓝 |(∫ y, f y ∂π') - ∫ y, f y ∂π|) := by
        exact (tendsto_const_nhds (x := ∫ y, f y ∂π')).sub (hπ f) |>.abs
      have hpowR : Tendsto (fun n : ℕ => r ^ n * R) atTop (𝓝 0) := by
        simpa using hpow.mul_const R
      have hC_tend : Tendsto (fun n : ℕ => K * (r ^ n * R)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := K)).mul hpowR
        simpa using h
      have hright : Tendsto
          (fun n : ℕ =>
            K * (r ^ n * R) +
              (2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal)
          atTop
          (𝓝 ((2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal)) := by
        have h := hC_tend.add
          (tendsto_const_nhds
            (x := (2 * M) * (π' {y : Vec d | R < ‖y‖}).toReal))
        simpa using h
      exact le_of_tendsto_of_tendsto hleft hright
        (Filter.Eventually.of_forall fun n => hbound_nR n R hR)
    let s : ℕ → Set (Vec d) := fun m => {y | (m : ℝ) < ‖y‖}
    have hs_meas : ∀ m : ℕ, MeasurableSet (s m) := fun m =>
      measurableSet_lt measurable_const continuous_norm.measurable
    have hanti : Antitone s := by
      intro a b hab y hy
      dsimp [s] at hy ⊢
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have hInter : (⋂ m : ℕ, s m) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      rw [Set.mem_iInter] at hy
      obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
      have hym : (m : ℝ) < ‖y‖ := hy m
      linarith
    have htail_enn : Tendsto (fun m : ℕ => π' (s m)) atTop (𝓝 (0 : ENNReal)) := by
      have h := MeasureTheory.tendsto_measure_iInter_atTop
        (μ := π') (s := s)
        (fun m => (hs_meas m).nullMeasurableSet) hanti
        ⟨0, measure_ne_top π' (s 0)⟩
      simpa [hInter] using h
    have htail_real : Tendsto (fun m : ℕ => (π' (s m)).toReal) atTop (𝓝 (0 : ℝ)) := by
      have h := (ENNReal.tendsto_toReal_iff
        (fun m => measure_ne_top π' (s m)) (by simp : (0 : ENNReal) ≠ ⊤)).mpr htail_enn
      simpa using h
    have htail_scaled : Tendsto
        (fun m : ℕ => (2 * M) * (π' (s m)).toReal) atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := 2 * M)).mul htail_real
      simpa using h
    have hzero_abs : |(∫ y, f y ∂π') - ∫ y, f y ∂π| ≤ 0 := by
      exact le_of_tendsto_of_tendsto
        (tendsto_const_nhds (x := |(∫ y, f y ∂π') - ∫ y, f y ∂π|))
        htail_scaled
        (Filter.Eventually.of_forall fun m =>
          hR_bound (m : ℝ) (Nat.cast_nonneg m))
    have hzero : |(∫ y, f y ∂π') - ∫ y, f y ∂π| = 0 :=
      le_antisymm hzero_abs (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  haveI : IsProbabilityMeasure π := hπ_prob
  have hchar : MeasureTheory.charFun π' = MeasureTheory.charFun π := by
    funext t
    unfold MeasureTheory.charFun
    let u : Vec d → ℝ := fun x => inner ℝ x t
    have hu_cont : Continuous u := continuous_id.inner continuous_const
    have hinner_diff : ∀ x y : Vec d,
        |u x - u y| ≤ ‖t‖ * ‖x - y‖ := by
      intro x y
      dsimp [u]
      rw [← inner_sub_left x y t]
      have h := abs_real_inner_le_norm (x - y) t
      simpa [mul_comm] using h
    have hcos_lip : ∀ x y : Vec d,
        |Real.cos (u x) - Real.cos (u y)| ≤ ‖t‖ * ‖x - y‖ := by
      intro x y
      have hd : |Real.cos (u x) - Real.cos (u y)| ≤ |u x - u y| := by
        have h := Real.lipschitzWith_cos.dist_le_mul (u x) (u y)
        simpa [Real.dist_eq] using h
      exact hd.trans (hinner_diff x y)
    have hsin_lip : ∀ x y : Vec d,
        |Real.sin (u x) - Real.sin (u y)| ≤ ‖t‖ * ‖x - y‖ := by
      intro x y
      have hd : |Real.sin (u x) - Real.sin (u y)| ≤ |u x - u y| := by
        have h := Real.lipschitzWith_sin.dist_le_mul (u x) (u y)
        simpa [Real.dist_eq] using h
      exact hd.trans (hinner_diff x y)
    let ccos : ContinuousMap (Vec d) ℝ :=
      ⟨fun x => Real.cos (u x), Real.continuous_cos.comp hu_cont⟩
    let csin : ContinuousMap (Vec d) ℝ :=
      ⟨fun x => Real.sin (u x), Real.continuous_sin.comp hu_cont⟩
    have hcos_pair : ∀ x y : Vec d, dist (ccos x) (ccos y) ≤ 2 := by
      intro x y
      have h1 := Real.abs_cos_le_one (u x)
      have h2 := Real.abs_cos_le_one (u y)
      have hpair : |Real.cos (u x) - Real.cos (u y)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      simpa [ccos, Real.dist_eq] using hpair
    have hsin_pair : ∀ x y : Vec d, dist (csin x) (csin y) ≤ 2 := by
      intro x y
      have h1 := Real.abs_sin_le_one (u x)
      have h2 := Real.abs_sin_le_one (u y)
      have hpair : |Real.sin (u x) - Real.sin (u y)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      simpa [csin, Real.dist_eq] using hpair
    let φcos : BoundedContinuousFunction (Vec d) ℝ :=
      BoundedContinuousFunction.mkOfBound ccos 2 hcos_pair
    let φsin : BoundedContinuousFunction (Vec d) ℝ :=
      BoundedContinuousFunction.mkOfBound csin 2 hsin_pair
    have hcosInt : (∫ x, φcos x ∂π') = ∫ x, φcos x ∂π :=
      hCompareBCF φcos ‖t‖ 1 (norm_nonneg t) (by norm_num)
        (by intro x y; simpa [φcos, ccos] using hcos_lip x y)
        (by intro x; simpa [φcos, ccos] using Real.abs_cos_le_one (u x))
    have hsinInt : (∫ x, φsin x ∂π') = ∫ x, φsin x ∂π :=
      hCompareBCF φsin ‖t‖ 1 (norm_nonneg t) (by norm_num)
        (by intro x y; simpa [φsin, csin] using hsin_lip x y)
        (by intro x; simpa [φsin, csin] using Real.abs_sin_le_one (u x))
    let fc : Vec d → ℂ := fun x => (Real.cos (u x) : ℂ)
    let fs : Vec d → ℂ := fun x => (Real.sin (u x) : ℂ)
    let hs : Vec d → ℂ := fun x => Complex.I * fs x
    have hfc_cont : Continuous fc :=
      Complex.ofRealCLM.continuous.comp (Real.continuous_cos.comp hu_cont)
    have hfs_cont : Continuous fs :=
      Complex.ofRealCLM.continuous.comp (Real.continuous_sin.comp hu_cont)
    have hhs_cont : Continuous hs := continuous_const.mul hfs_cont
    have hfc_bd : ∀ x : Vec d, ‖fc x‖ ≤ 1 := by
      intro x
      change ‖(Real.cos (u x) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]
      exact Real.abs_cos_le_one (u x)
    have hfs_bd : ∀ x : Vec d, ‖fs x‖ ≤ 1 := by
      intro x
      change ‖(Real.sin (u x) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]
      exact Real.abs_sin_le_one (u x)
    have hhs_bd : ∀ x : Vec d, ‖hs x‖ ≤ 1 := by
      intro x
      simpa [hs, hfs_bd x] using hfs_bd x
    have hfc_int' : Integrable fc π' :=
      Integrable.of_bound hfc_cont.aestronglyMeasurable 1 (ae_of_all _ hfc_bd)
    have hfc_int : Integrable fc π :=
      Integrable.of_bound hfc_cont.aestronglyMeasurable 1 (ae_of_all _ hfc_bd)
    have hhs_int' : Integrable hs π' :=
      Integrable.of_bound hhs_cont.aestronglyMeasurable 1 (ae_of_all _ hhs_bd)
    have hhs_int : Integrable hs π :=
      Integrable.of_bound hhs_cont.aestronglyMeasurable 1 (ae_of_all _ hhs_bd)
    have hcos_real_int' : Integrable (fun x : Vec d => Real.cos (u x)) π' :=
      Integrable.of_bound
        ((Real.continuous_cos.comp hu_cont).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u x))
    have hcos_real_int : Integrable (fun x : Vec d => Real.cos (u x)) π :=
      Integrable.of_bound
        ((Real.continuous_cos.comp hu_cont).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u x))
    have hsin_real_int' : Integrable (fun x : Vec d => Real.sin (u x)) π' :=
      Integrable.of_bound
        ((Real.continuous_sin.comp hu_cont).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u x))
    have hsin_real_int : Integrable (fun x : Vec d => Real.sin (u x)) π :=
      Integrable.of_bound
        ((Real.continuous_sin.comp hu_cont).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u x))
    have hfcIntEq : (∫ x : Vec d, fc x ∂π') = ∫ x : Vec d, fc x ∂π := by
      have h1 : (∫ x : Vec d, fc x ∂π') =
          Complex.ofRealCLM (∫ x : Vec d, Real.cos (u x) ∂π') := by
        simpa [fc] using Complex.ofRealCLM.integral_comp_comm hcos_real_int'
      have h2 : (∫ x : Vec d, fc x ∂π) =
          Complex.ofRealCLM (∫ x : Vec d, Real.cos (u x) ∂π) := by
        simpa [fc] using Complex.ofRealCLM.integral_comp_comm hcos_real_int
      calc
        (∫ x : Vec d, fc x ∂π')
          = Complex.ofRealCLM (∫ x : Vec d, Real.cos (u x) ∂π') := h1
        _ = Complex.ofRealCLM (∫ x : Vec d, Real.cos (u x) ∂π) := by
            rw [show (∫ x : Vec d, Real.cos (u x) ∂π') =
              ∫ x : Vec d, Real.cos (u x) ∂π by
                simpa [φcos, ccos] using hcosInt]
        _ = ∫ x : Vec d, fc x ∂π := h2.symm
    have hfsComplexIntEq :
        (∫ x : Vec d, fs x ∂π') = ∫ x : Vec d, fs x ∂π := by
      have h1 : (∫ x : Vec d, fs x ∂π') =
          Complex.ofRealCLM (∫ x : Vec d, Real.sin (u x) ∂π') := by
        simpa [fs] using Complex.ofRealCLM.integral_comp_comm hsin_real_int'
      have h2 : (∫ x : Vec d, fs x ∂π) =
          Complex.ofRealCLM (∫ x : Vec d, Real.sin (u x) ∂π) := by
        simpa [fs] using Complex.ofRealCLM.integral_comp_comm hsin_real_int
      calc
        (∫ x : Vec d, fs x ∂π')
          = Complex.ofRealCLM (∫ x : Vec d, Real.sin (u x) ∂π') := h1
        _ = Complex.ofRealCLM (∫ x : Vec d, Real.sin (u x) ∂π) := by
            rw [show (∫ x : Vec d, Real.sin (u x) ∂π') =
              ∫ x : Vec d, Real.sin (u x) ∂π by
                simpa [φsin, csin] using hsinInt]
        _ = ∫ x : Vec d, fs x ∂π := h2.symm
    have hhsIntEq : (∫ x : Vec d, hs x ∂π') = ∫ x : Vec d, hs x ∂π := by
      have h1 : (∫ x : Vec d, hs x ∂π') =
          Complex.I * ∫ x : Vec d, fs x ∂π' := by
        simpa [hs] using
          (MeasureTheory.integral_const_mul (μ := π') Complex.I fs)
      have h2 : (∫ x : Vec d, hs x ∂π) =
          Complex.I * ∫ x : Vec d, fs x ∂π := by
        simpa [hs] using
          (MeasureTheory.integral_const_mul (μ := π) Complex.I fs)
      calc
        (∫ x : Vec d, hs x ∂π')
          = Complex.I * ∫ x : Vec d, fs x ∂π' := h1
        _ = Complex.I * ∫ x : Vec d, fs x ∂π := by rw [hfsComplexIntEq]
        _ = ∫ x : Vec d, hs x ∂π := h2.symm
    have hfun : (fun x : Vec d => Complex.exp ((u x : ℂ) * Complex.I)) =
        fun x : Vec d => fc x + hs x := by
      funext x
      rw [Complex.exp_mul_I]
      simp [fc, hs, fs, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
    have hformula' :
        (∫ x : Vec d, Complex.exp ((u x : ℂ) * Complex.I) ∂π') =
          (∫ x : Vec d, fc x ∂π') + ∫ x : Vec d, hs x ∂π' := by
      rw [hfun]
      exact MeasureTheory.integral_add hfc_int' hhs_int'
    have hformula :
        (∫ x : Vec d, Complex.exp ((u x : ℂ) * Complex.I) ∂π) =
          (∫ x : Vec d, fc x ∂π) + ∫ x : Vec d, hs x ∂π := by
      rw [hfun]
      exact MeasureTheory.integral_add hfc_int hhs_int
    change (∫ x : Vec d, Complex.exp ((u x : ℂ) * Complex.I) ∂π') =
      ∫ x : Vec d, Complex.exp ((u x : ℂ) * Complex.I) ∂π
    rw [hformula', hformula, hfcIntEq, hhsIntEq]
  exact MeasureTheory.Measure.ext_of_charFun hchar
  /- @proof-region region.target-node.session.fb32e10937cb1607 end -/

end Statlib.Imported

