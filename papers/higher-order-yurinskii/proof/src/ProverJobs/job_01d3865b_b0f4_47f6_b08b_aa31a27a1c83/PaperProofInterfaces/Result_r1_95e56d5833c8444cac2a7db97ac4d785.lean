import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ExternalNodes.Node_f720071706e0429a9ebd
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Vocabulary
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ProvedNodes
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

theorem Theorem_2_2 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i)) (hYmeas : ∀ i : Fin n, Measurable (Y i))
    (hXindep : iIndepFun X μ) (hYindep : iIndepFun Y μ)
    (k : ℕ) (gamma : ℝ) (hgammaPos : 0 < gamma) (hgammaLe : gamma ≤ 1)
    (hMoment : ∀ i : Fin n, Integrable
      (fun ω => Real.rpow (yurinskiiNormTwo (X i ω)) ((k : ℝ) + gamma) +
        Real.rpow (yurinskiiNormTwo (Y i ω)) ((k : ℝ) + gamma)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hHomogeneous : ∀ a : Fin d → ℕ, 1 ≤ yurinskiiDegree a → yurinskiiDegree a ≤ m →
      ∃ muX muY : ℝ, ∀ i : Fin n,
        yurinskiiMoment μ (X i) a = muX ∧ yurinskiiMoment μ (Y i) a = muY)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kOrder : ℕ → ℕ) (hOrder : ∀ ell : ℕ, m < ell → ell ≤ k → kOrder ell ≤ m)
    (t eta : ℝ) (ht : 0 < t) (heta : 0 < eta) :
    let phi : ℝ := yurinskiiPhi p d t
    ∃ coupling : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
      IsProbabilityMeasure coupling ∧
      IdentDistrib (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1)
        (fun ω : Ω => ∑ i : Fin n, X i ω) coupling μ ∧
      IdentDistrib (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2)
        (fun ω : Ω => ∑ i : Fin n, Y i ω) coupling μ ∧
      coupling.real {z | 3 * eta < yurinskiiNormP p (z.1 - z.2)} ≤
        2 * Real.exp (-(t ^ (2 : ℕ)) / 2) +
          (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma * phi ^ k /
            Real.rpow eta ((k : ℝ) + gamma) +
          yurinskiiDelta μ X Y k (phi / eta) +
          yurinskiiGamma μ X Y p m k kOrder gamma eta (phi / eta)
:= by
  /- @proof-region region.root.15d4221e47d8 begin -/
  classical
  dsimp only
  let phi := yurinskiiPhi p d t
  change ∃ coupling : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
      IsProbabilityMeasure coupling ∧
      IdentDistrib Prod.fst (fun ω => ∑ i, X i ω) coupling μ ∧
      IdentDistrib Prod.snd (fun ω => ∑ i, Y i ω) coupling μ ∧
      coupling.real {z | 3 * eta < yurinskiiNormP p (z.1 - z.2)} ≤
        2 * Real.exp (-(t ^ (2 : ℕ)) / 2) +
          (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma * phi ^ k /
            Real.rpow eta ((k : ℝ) + gamma) +
          yurinskiiDelta μ X Y k (phi / eta) +
          yurinskiiGamma μ X Y p m k kOrder gamma eta (phi / eta)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hphi : 0 < phi := by
    unfold phi yurinskiiPhi
    split_ifs
    · linarith [Real.sqrt_nonneg (2 * Real.log (2 * (d : ℝ)))]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hdR.le _))
        (mul_pos (Real.rpow_pos_of_pos hdR _) ht)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hdR.le _)) ht
  let sigma := eta / phi
  have hsigma : 0 < sigma := div_pos heta hphi
  have hetaSigma : eta / sigma = phi := by
    dsimp [sigma]
    field_simp
  have hinvSigma : 1 / sigma = phi / eta := by
    dsimp [sigma]
    field_simp
  let S : Ω → Fin d → ℝ := fun ω => ∑ i, X i ω
  let T : Ω → Fin d → ℝ := fun ω => ∑ i, Y i ω
  let b : ℝ := 2 * Real.exp (-(t ^ (2 : ℕ)) / 2) +
    (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma * phi ^ k /
      Real.rpow eta ((k : ℝ) + gamma) +
    yurinskiiDelta μ X Y k (phi / eta) +
    yurinskiiGamma μ X Y p m k kOrder gamma eta (phi / eta)
  change ∃ coupling : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
    IsProbabilityMeasure coupling ∧ IdentDistrib Prod.fst S coupling μ ∧
      IdentDistrib Prod.snd T coupling μ ∧
        coupling.real {z | 3 * eta < yurinskiiNormP p (z.1 - z.2)} ≤ b
  have hcompFactor : (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma /
      (sigma ^ k * Real.rpow eta gamma) =
      (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma * phi ^ k /
        Real.rpow eta ((k : ℝ) + gamma) := by
    change _ = _ / eta ^ ((k : ℝ) + gamma)
    rw [Real.rpow_add heta, Real.rpow_natCast]
    dsimp [sigma]
    rw [div_pow]
    have h1 : phi ^ k ≠ 0 := pow_ne_zero _ hphi.ne'
    have h2 : eta ^ k ≠ 0 := pow_ne_zero _ heta.ne'
    have h3 : eta.rpow gamma ≠ 0 := (Real.rpow_pos_of_pos heta _).ne'
    field_simp
  let E := Fin d → ℝ
  let L := PiLp p (fun _ : Fin d => ℝ)
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let F : E → L := WithLp.toLp p
  have hF : Continuous F := PiLp.continuous_toLp p _
  have hnorm (x : E) : yurinskiiNormP p x = ‖F x‖ := by
    by_cases h : p = ⊤
    · subst p
      simpa only [yurinskiiNormP, if_pos rfl, F] using (PiLp.norm_toLp x).symm
    · have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
      rw [yurinskiiNormP, if_neg h]
      simp only [F, PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 h), Real.norm_eq_abs]
      rfl
  have hdist (x y : E) : yurinskiiNormP p (x - y) = dist (F x) (F y) := by
    rw [hnorm, dist_eq_norm]
    exact congrArg norm (WithLp.toLp_sub p x y)
  have hS : Measurable S := by
    dsimp only [S]
    fun_prop
  have hT : Measurable T := by
    dsimp only [T]
    fun_prop
  let gaussian : Measure E := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let eps : ℝ := gaussian.real {z : E | eta / sigma < yurinskiiNormP p z}
  have heps : eps ≤ Real.exp (-(t ^ (2 : ℕ)) / 2) := by
    dsimp only [eps]
    rw [hetaSigma]
    exact gaussian_lp_tail_6d47016e d hd p hp t ht.le
  let enlarge (A : Set E) (r : ℝ) : Set E :=
    {x | ∃ a ∈ A, yurinskiiNormP p (x - a) < r}
  have hOpen (A : Set E) (r : ℝ) : IsOpen (enlarge A r) := by
    have heq : enlarge A r = ⋃ a ∈ A, F ⁻¹' Metric.ball (F a) r := by
      ext x
      simp only [enlarge, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage,
        Metric.mem_ball, hdist]
      tauto
    rw [heq]
    exact isOpen_iUnion fun a => isOpen_iUnion fun _ => Metric.isOpen_ball.preimage hF
  have hUniform (A : Set E) (hA : MeasurableSet A) :
      μ.real (S ⁻¹' A) ≤ μ.real (T ⁻¹' enlarge A (3 * eta)) + b := by
    let g : E → ℝ := fun x =>
      @ite ℝ (A = ∅) (Classical.propDecidable (A = ∅)) 0
        (max 0 (1 - sInf ((fun z : E => yurinskiiNormP p (x - z)) '' enlarge A eta) / eta))
    let f : E → ℝ := fun x => ∫ z, g (x + sigma • z) ∂gaussian
    have hsand : Continuous f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ x, (1 - eps) * A.indicator (fun _ => (1 : ℝ)) x ≤ f x ∧
          f x ≤ eps + (1 - eps) * (enlarge A (3 * eta)).indicator (fun _ => (1 : ℝ)) x :=
      gaussian_cutoff_sandwich_8b3d7c50 d hd p hp A hA eta sigma heta hsigma
    have hcompare : (∫ ω, f (S ω) - f (T ω) ∂μ) ≤
        (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma / (sigma ^ k * eta.rpow gamma) +
          yurinskiiDelta μ X Y k (1 / sigma) +
          yurinskiiGamma μ X Y p m k kOrder gamma eta (1 / sigma) := by
      have hc := PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.paper_8667a531399f48ca9eb1f4447c47faff
        μ n d hn hd X Y hXmeas hYmeas hXindep hYindep k gamma hgammaPos hgammaLe
        hMoment m hm hHomogeneous p hp kOrder hOrder A hA eta sigma heta hsigma
      dsimp only at hc
      have heq : f = PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.yurinskiiSmooth A p eta sigma := by
        unfold f g gaussian PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.yurinskiiSmooth
          PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.yurinskiiCutoff
          PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.yurinskiiStdGaussian
        funext x
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        let y := x + sigma • z
        let B := F '' enlarge A eta
        let D : ℝ≥0∞ := ⨅ u : enlarge A eta, ENNReal.ofReal (yurinskiiNormP p (y - u.1))
        change (if A = ∅ then 0 else max 0 (1 - sInf ((fun u : E =>
          yurinskiiNormP p (y - u)) '' enlarge A eta) / eta)) =
          (if D = ⊤ then 0 else max (1 - D.toReal / eta) 0)
        have hD : D = Metric.infEDist (F y) B := by
          apply le_antisymm
          · by_contra! hlt
            obtain ⟨_, ⟨u, hu, rfl⟩, hlt'⟩ := Metric.infEDist_lt_iff.mp hlt
            rw [edist_dist, ← hdist] at hlt'
            have hu' : D ≤ ENNReal.ofReal (yurinskiiNormP p (y - u)) :=
              iInf_le _ (⟨u, hu⟩ : enlarge A eta)
            exact (not_lt_of_ge hu') hlt'
          · dsimp only [D]
            apply le_iInf
            intro u
            rw [hdist, ← edist_dist]
            exact Metric.infEDist_le_edist_of_mem ⟨u.1, u.2, rfl⟩
        rw [hD]
        by_cases hEmpty : A = ∅
        · have hB : B = ∅ := by simp [B, enlarge, hEmpty]
          simp [hEmpty, hB, Metric.infEDist_empty]
        · have hB : B.Nonempty := by
            obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
            refine ⟨F a, a, ⟨a, ha, ?_⟩, rfl⟩
            rw [hdist, dist_self]
            exact heta
          rw [if_neg hEmpty, if_neg (Metric.infEDist_ne_top hB), max_comm]
          have hset : (fun u : E => yurinskiiNormP p (y - u)) '' enlarge A eta =
              Set.range (fun v : B => dist (F y) v.1) := by
            ext r
            constructor
            · rintro ⟨u, hu, rfl⟩
              exact ⟨⟨F u, u, hu, rfl⟩, (hdist y u).symm⟩
            · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
              exact ⟨u, hu, hdist y u⟩
          have hreal : sInf ((fun u : E => yurinskiiNormP p (y - u)) '' enlarge A eta) =
              Metric.infDist (F y) B := by
            rw [hset, Metric.infDist_eq_iInf]
            rfl
          rw [hreal]
          rfl
      rw [heq]
      exact hc
    have heps0 : 0 ≤ eps := ENNReal.toReal_nonneg
    let I : Ω → ℝ := (S ⁻¹' A).indicator (fun _ => 1)
    let J : Ω → ℝ := (T ⁻¹' enlarge A (3 * eta)).indicator (fun _ => 1)
    have hIA (ω : Ω) : I ω = A.indicator (fun _ => (1 : ℝ)) (S ω) := rfl
    have hJA (ω : Ω) : J ω = (enlarge A (3 * eta)).indicator (fun _ => (1 : ℝ)) (T ω) := rfl
    have hI : Integrable I μ := (integrable_const (1 : ℝ)).indicator (hS hA)
    have hJ : Integrable J μ := (integrable_const (1 : ℝ)).indicator (hT (hOpen _ _).measurableSet)
    have hfInt (U : Ω → E) (hU : Measurable U) : Integrable (fun ω => f (U ω)) μ :=
      (integrable_const (1 : ℝ)).mono' (hsand.1.measurable.comp hU).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsand.2.1 (U ω)).1]
          exact (hsand.2.1 (U ω)).2)
    have hlow : (∫ ω, I ω - eps ∂μ) ≤ ∫ ω, f (S ω) ∂μ := by
      refine integral_mono (hI.sub (integrable_const _)) (hfInt S hS) fun ω => ?_
      rw [hIA]
      have hh := (hsand.2.2 (S ω)).1
      by_cases hw : S ω ∈ A <;> simp [Set.indicator, hw] at hh ⊢
      · exact hh
      · linarith [(hsand.2.1 (S ω)).1]
    have hupp : (∫ ω, f (T ω) ∂μ) ≤ ∫ ω, J ω + eps ∂μ := by
      refine integral_mono (hfInt T hT) (hJ.add (integrable_const _)) fun ω => ?_
      rw [hJA]
      have hh := (hsand.2.2 (T ω)).2
      by_cases hw : T ω ∈ enlarge A (3 * eta) <;> simp [Set.indicator, hw] at hh ⊢
      · linarith [(hsand.2.1 (T ω)).2]
      · exact hh
    have hIntI : (∫ ω, I ω ∂μ) = μ.real (S ⁻¹' A) := by
      dsimp only [I]
      rw [integral_indicator (hS hA), setIntegral_const]
      simp
    have hIntJ : (∫ ω, J ω ∂μ) = μ.real (T ⁻¹' enlarge A (3 * eta)) := by
      dsimp only [J]
      rw [integral_indicator (hT (hOpen _ _).measurableSet), setIntegral_const]
      simp
    rw [integral_sub hI (integrable_const _), hIntI, integral_const,
      measureReal_univ_eq_one, one_smul] at hlow
    rw [integral_add hJ (integrable_const _), hIntJ, integral_const,
      measureReal_univ_eq_one, one_smul] at hupp
    rw [integral_sub (hfInt S hS) (hfInt T hT), hcompFactor, hinvSigma] at hcompare
    dsimp only [b]
    linarith
  have hb : 0 ≤ b := by
    simpa [enlarge] using hUniform ∅ MeasurableSet.empty
  let G : L → E := WithLp.ofLp
  have hG : Continuous G := PiLp.continuous_ofLp p _
  have hGF (x : E) : G (F x) = x := rfl
  have hFG (x : L) : F (G x) = x := by cases x; rfl
  let P := Measure.map (F ∘ S) μ
  let Q := Measure.map (F ∘ T) μ
  have hFS : Measurable (F ∘ S) := hF.measurable.comp hS
  have hFT : Measurable (F ∘ T) := hF.measurable.comp hT
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hFS.aemeasurable
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hFT.aemeasurable
  have hPQ (A : Set L) (hA : MeasurableSet A) :
      P A ≤ Q {y : L | Metric.infEDist y A ≤ ENNReal.ofReal (3 * eta)} + ENNReal.ofReal b := by
    let C : Set L := {y : L | Metric.infEDist y A ≤ ENNReal.ofReal (3 * eta)}
    have hC : MeasurableSet C := measurableSet_le (measurable_id.infEDist) measurable_const
    have hsub : T ⁻¹' enlarge (F ⁻¹' A) (3 * eta) ⊆ (F ∘ T) ⁻¹' C := by
      intro ω hω
      obtain ⟨a, ha, hlt⟩ := hω
      change Metric.infEDist (F (T ω)) A ≤ ENNReal.ofReal (3 * eta)
      have ha' : F a ∈ A := ha
      have hle : Metric.infEDist (F (T ω)) A ≤ edist (F (T ω)) (F a) :=
        Metric.infEDist_le_edist_of_mem ha'
      exact hle.trans (by rw [edist_dist, ← hdist]; exact ENNReal.ofReal_le_ofReal hlt.le)
    have hineq := (hUniform (F ⁻¹' A) (hF.measurable hA)).trans
      (add_le_add_left (measureReal_mono (μ := μ) hsub) b)
    change P A ≤ Q C + ENNReal.ofReal b
    have hP : P A = μ ((F ∘ S) ⁻¹' A) := Measure.map_apply hFS hA
    have hQ : Q C = μ ((F ∘ T) ⁻¹' C) := Measure.map_apply hFT hC
    rw [hP, hQ]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hb]
    exact hineq
  obtain ⟨π, hπ, hπ₁, hπ₂, hπtail⟩ :=
    ext_strassen_s_theorem_pollard_2002_section_10_3_6515c10a P Q (3 * eta) b (by positivity) hb hPQ
  letI : IsProbabilityMeasure π := hπ
  let H : L × L → E × E := fun z => (G z.1, G z.2)
  have hH : Measurable H := (hG.measurable.comp measurable_fst).prodMk (hG.measurable.comp measurable_snd)
  let coupling := Measure.map H π
  refine ⟨coupling, Measure.isProbabilityMeasure_map hH.aemeasurable,
    ⟨measurable_fst.aemeasurable, hS.aemeasurable, ?_⟩,
    ⟨measurable_snd.aemeasurable, hT.aemeasurable, ?_⟩, ?_⟩
  · change Measure.map Prod.fst (Measure.map H π) = Measure.map S μ
    rw [Measure.map_map measurable_fst hH]
    change Measure.map (G ∘ Prod.fst) π = _
    rw [← Measure.map_map hG.measurable measurable_fst, hπ₁]
    change Measure.map G (Measure.map (F ∘ S) μ) = _
    rw [Measure.map_map hG.measurable hFS]
    rfl
  · change Measure.map Prod.snd (Measure.map H π) = Measure.map T μ
    rw [Measure.map_map measurable_snd hH]
    change Measure.map (G ∘ Prod.snd) π = _
    rw [← Measure.map_map hG.measurable measurable_snd, hπ₂]
    change Measure.map G (Measure.map (F ∘ T) μ) = _
    rw [Measure.map_map hG.measurable hFT]
    rfl
  · have hEvent : MeasurableSet {z : E × E | 3 * eta < yurinskiiNormP p (z.1 - z.2)} := by
      have hC : Continuous (fun z : E × E => yurinskiiNormP p (z.1 - z.2)) := by
        simp only [hdist]
        exact (hF.comp continuous_fst).dist (hF.comp continuous_snd)
      exact measurableSet_lt measurable_const hC.measurable
    change ((Measure.map H π) {z : E × E | 3 * eta < yurinskiiNormP p (z.1 - z.2)}).toReal ≤ b
    rw [Measure.map_apply hH hEvent]
    have hpre : H ⁻¹' {z : E × E | 3 * eta < yurinskiiNormP p (z.1 - z.2)} =
        {z : L × L | 3 * eta < dist z.1 z.2} := by
      ext z
      change (3 * eta < yurinskiiNormP p (G z.1 - G z.2)) ↔ (3 * eta < dist z.1 z.2)
      rw [hdist, hFG, hFG]
    rw [hpre, ← ENNReal.toReal_ofReal hb]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hπtail
  /- @proof-region region.root.15d4221e47d8 end -/

end Statlib.Imported

