import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3180792224_e725c6c6_635bf3b9
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_71621284_6bac3637_0a608fe1

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem smooth_compact_sequence_approx_slice_derivatives_21459f33 : ∀ {d n : ℕ} (hn : 0 < n)
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K)
    (hK_comp : HasCompactSupport K)
    (DK : (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hDK : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ (i : Fin n) (a : Fin d),
        DK x i a =
          pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a),
    ∃ φ : ℕ → (Fin n → DataSpace d) → ℝ,
      (∀ m : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ m)) ∧
      (∀ m : ℕ, HasCompactSupport (φ m)) ∧
      (∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        Tendsto (fun m : ℕ => φ m x) atTop (𝓝 (K x))) ∧
      (∀ (i : Fin n) (a : Fin d),
        ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          Tendsto (fun m : ℕ =>
            pderiv (fun y : DataSpace d => φ m (Function.update x i y)) (x i) a)
            atTop (𝓝 (DK x i a))) ∧
      (∃ B : ℝ, 0 ≤ B ∧
        ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          ∀ m : ℕ, |φ m x| ≤ B) ∧
      (∀ (i : Fin n) (a : Fin d),
        ∃ Bia : ℝ, 0 ≤ Bia ∧
          ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
            ∀ m : ℕ,
              |pderiv (fun y : DataSpace d => φ m (Function.update x i y))
                  (x i) a| ≤ Bia) := by
  /- @proof-region region.target-node.session.9bab75dc5070ba42 begin -/
  intro d n hn K hK_lip hK_comp DK hDK
  classical
  obtain ⟨ρ, hρ_smooth, hρ_supp, hρ_nonneg, hρ_int, hρ_mass, hρ_ae⟩ :=
    mollifier_sequence_l1_ae_ones_6bac3637 (d := d) (n := n) hn
  have hK_cont : Continuous K := hK_lip.continuous
  have hK_int : Integrable K (volume : Measure (Fin n → DataSpace d)) :=
    hK_cont.integrable_of_hasCompactSupport hK_comp
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuous hK_cont
  let M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hK_bound : ∀ x : Fin n → DataSpace d, |K x| ≤ M := by
    intro x
    have hx := hM0 x
    rw [Real.norm_eq_abs] at hx
    exact le_trans hx (le_max_left _ _)
  have hS_bdd : Bornology.IsBounded (tsupport K) := hK_comp.isBounded
  obtain ⟨R0, hR0⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Fin n → DataSpace d)).1 hS_bdd
  let R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by
    dsimp [R]
    positivity
  have hS_sub_ball : tsupport K ⊆ Metric.closedBall (0 : Fin n → DataSpace d) R := by
    intro z hz
    have hz0 : z ∈ Metric.closedBall (0 : Fin n → DataSpace d) R0 := hR0 hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz0 ⊢
    have : R0 ≤ max R0 0 := le_max_left _ _
    linarith
  let B : Set (Fin n → DataSpace d) := Metric.closedBall (0 : Fin n → DataSpace d) R
  have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall (0 : Fin n → DataSpace d) R
  have hB_lip : ∃ C : NNReal, LipschitzOnWith C K B :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB_compact
      (hK_lip.locallyLipschitzOn (s := B))
  obtain ⟨C, hC⟩ := hB_lip
  have hzero_outside : ∀ z : Fin n → DataSpace d, z ∉ tsupport K → K z = 0 := by
    intro z hz
    by_contra h
    exact hz (subset_closure (show z ∈ Function.support K from by simpa [Function.mem_support] using h))
  have hstep : ∀ x y : Fin n → DataSpace d, x ∈ B → y ∉ B →
      dist (K x) (K y) ≤ (C : ℝ) * dist x y := by
    intro x y hx hy
    have hxnorm : ‖x‖ ≤ R := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    have hynorm : R < ‖y‖ := by
      have : ¬ ‖y‖ ≤ R := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
      exact lt_of_not_ge this
    let g : ℝ → ℝ := fun t => ‖(1 - t) • x + t • y‖
    have hcont : Continuous g := by
      dsimp [g]
      continuity
    have hRmem : R ∈ Set.Icc (g 0) (g 1) := by
      constructor
      · simpa [g] using hxnorm
      · simpa [g] using le_of_lt hynorm
    obtain ⟨t, htmem, hgt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn hRmem
    have ht0 : 0 ≤ t := htmem.1
    have ht1 : t ≤ 1 := htmem.2
    let z : Fin n → DataSpace d := (1 - t) • x + t • y
    have hznorm : ‖z‖ = R := by simpa [g, z] using hgt
    have hzB : z ∈ B := by
      change dist z 0 ≤ R
      rw [dist_zero_right]
      exact le_of_eq hznorm
    have hz_notS : z ∉ tsupport K := by
      intro hzS
      have hzR0 := hR0 hzS
      rw [Metric.mem_closedBall, dist_zero_right] at hzR0
      have hR0le : R0 ≤ max R0 0 := le_max_left _ _
      have hRlt : R0 < R := by dsimp [R]; linarith
      linarith
    have hz0 : K z = 0 := hzero_outside z hz_notS
    have hy0 : K y = 0 := hzero_outside y (by
      intro hyS
      exact hy (hS_sub_ball hyS))
    have hxz : x - z = t • (x - y) := by
      dsimp [z]
      ext i a
      simp
      ring
    have hxznorm : ‖x - z‖ ≤ ‖x - y‖ := by
      rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg (x - y)]
    calc
      dist (K x) (K y) = |K x - K y| := Real.dist_eq _ _
      _ = ‖K x - K z‖ := by rw [hy0, hz0, sub_zero, Real.norm_eq_abs]
      _ ≤ (C : ℝ) * ‖x - z‖ := hC.norm_sub_le hx hzB
      _ ≤ (C : ℝ) * ‖x - y‖ := by
        exact mul_le_mul_of_nonneg_left hxznorm C.coe_nonneg
      _ = (C : ℝ) * dist x y := by rw [dist_eq_norm]
  have hdist_all : ∀ x y : Fin n → DataSpace d,
      dist (K x) (K y) ≤ (C : ℝ) * dist x y := by
    intro x y
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · rw [dist_eq_norm, dist_eq_norm]
        simpa [Real.norm_eq_abs] using hC.norm_sub_le hx hy
      · exact hstep x y hx hy
    · by_cases hy : y ∈ B
      · have h := hstep y x hy hx
        rwa [dist_comm (K y) (K x), dist_comm y x] at h
      · have hx0 : K x = 0 := hzero_outside x (by
          intro hxS; exact hx (hS_sub_ball hxS))
        have hy0 : K y = 0 := hzero_outside y (by
          intro hyS; exact hy (hS_sub_ball hyS))
        simp [hx0, hy0]
        exact mul_nonneg C.coe_nonneg dist_nonneg
  have hK_lip_global : LipschitzWith C K := by
    rw [lipschitzWith_iff_dist_le_mul]
    exact hdist_all
  have hslice_lip : ∀ (x : Fin n → DataSpace d) (i : Fin n),
      LipschitzWith C (fun y : DataSpace d => K (Function.update x i y)) := by
    intro x i
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    refine le_trans (hdist_all (Function.update x i y) (Function.update x i z)) ?_
    have hupd : dist (Function.update x i y) (Function.update x i z) ≤ dist y z := by
      rw [dist_pi_le_iff]
      · intro j
        by_cases hji : j = i
        · subst hji
          simp
        · have hxj : Function.update x i y j = x j := by simp [hji]
          have hxj' : Function.update x i z j = x j := by simp [hji]
          rw [hxj, hxj', dist_self]
          exact dist_nonneg
      · exact dist_nonneg
    exact mul_le_mul_of_nonneg_left hupd C.coe_nonneg
  have hpderiv_bound_all : ∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a| ≤ (C : ℝ) := by
    intro x i a
    have hb :
        ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)‖ ≤
          (C : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ
        (f := fun y : DataSpace d => K (Function.update x i y))
        (x₀ := x i) (hslice_lip x i)
    have hdir : ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ ≤ 1 := by
      rw [← dist_zero_right]
      refine (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
      intro j
      by_cases hja : j = a
      · subst hja
        simp
      · simp [Pi.single_eq_of_ne hja]
    have hnorm := (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)).le_opNorm
      (Pi.single a (1 : ℝ) : DataSpace d)
    have hp : |pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a| =
        ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ) : DataSpace d)‖ := by
      rw [pderiv, Real.norm_eq_abs]
    rw [hp]
    calc
      ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ) : DataSpace d)‖
          ≤ ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)‖ *
              ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ := hnorm
      _ ≤ ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)‖ * 1 := by
            exact mul_le_mul_of_nonneg_left hdir (norm_nonneg _)
      _ = ‖fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)‖ := mul_one _
      _ ≤ (C : ℝ) := hb
  have hDK_bound_ae : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ (i : Fin n) (a : Fin d), |DK x i a| ≤ (C : ℝ) := by
    filter_upwards [hDK] with x hx i a
    rw [hx i a]
    exact hpderiv_bound_all x i a
  have hpderiv_eq_lineDeriv : ∀ (x : Fin n → DataSpace d),
      DifferentiableAt ℝ K x →
      ∀ (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a =
          lineDeriv ℝ K x (Pi.single i (Pi.single a (1 : ℝ))) := by
    intro x hDiff i a
    let L : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
      ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))
    let F : DataSpace d → ℝ := fun y => K (Function.update x i y)
    have hupd : HasFDerivAt (Function.update x i) L (x i) :=
      hasFDerivAt_update x (i := i) (x i)
    have hK_at : HasFDerivAt K (fderiv ℝ K x) (Function.update x i (x i)) := by
      simpa using hDiff.hasFDerivAt
    have hcomp : HasFDerivAt F ((fderiv ℝ K x).comp L) (x i) :=
      HasFDerivAt.comp (x i) hK_at hupd
    let e : DataSpace d := Pi.single a (1 : ℝ)
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hL : L e = v := by
      ext j b
      by_cases hji : j = i
      · subst hji
        simp [L, e, v, ContinuousLinearMap.pi]
      · simp [L, e, v, ContinuousLinearMap.pi, hji]
    have hline : lineDeriv ℝ K x v = fderiv ℝ K x v := by
      have h := (hDiff.hasFDerivAt.hasLineDerivAt v).lineDeriv
      simpa using h
    calc
      pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a
          = fderiv ℝ F (x i) e := by rfl
      _ = (((fderiv ℝ K x).comp L) e) := by rw [hcomp.fderiv]
      _ = fderiv ℝ K x (L e) := by rfl
      _ = fderiv ℝ K x v := by rw [hL]
      _ = lineDeriv ℝ K x v := hline.symm
  have hline_meas : ∀ (i : Fin n) (a : Fin d),
      AEStronglyMeasurable
        (fun x : Fin n → DataSpace d =>
          lineDeriv ℝ K x (Pi.single i (Pi.single a (1 : ℝ))))
        (volume : Measure (Fin n → DataSpace d)) := by
    intro i a
    exact (hK_lip_global.memLp_lineDeriv (μ := (volume : Measure (Fin n → DataSpace d)))
      (Pi.single i (Pi.single a (1 : ℝ)))).aestronglyMeasurable
  have hDK_eq_lineDeriv_ae : ∀ (i : Fin n) (a : Fin d),
      (fun x : Fin n → DataSpace d => DK x i a) =ᵐ[volume]
        (fun x : Fin n → DataSpace d =>
          lineDeriv ℝ K x (Pi.single i (Pi.single a (1 : ℝ)))) := by
    intro i a
    filter_upwards [hDK,
      hK_lip_global.ae_differentiableAt (μ := (volume : Measure (Fin n → DataSpace d)))]
      with x hdx hDiff
    rw [hdx i a]
    exact hpderiv_eq_lineDeriv x hDiff i a
  have hpderiv_zero_outside : ∀ (x : Fin n → DataSpace d), x ∉ tsupport K →
      ∀ (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a = 0 := by
    intro x hxS i a
    have hopen : IsOpen (tsupport K)ᶜ := hK_comp.isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hxS
    let F : DataSpace d → ℝ := fun y => K (Function.update x i y)
    have hEq : F =ᶠ[𝓝 (x i)] fun _ : DataSpace d => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (x i) hε] with y hy
      have hyball : dist y (x i) < ε := by simpa [Metric.mem_ball] using hy
      have hxdist : dist (Function.update x i y) x ≤ dist y (x i) := by
        rw [dist_pi_le_iff]
        · intro j
          by_cases hji : j = i
          · subst hji
            simp
          · have h1 : Function.update x i y j = x j := by simp [hji]
            rw [h1, dist_self]
            exact dist_nonneg
        · exact dist_nonneg
      have hmem : Function.update x i y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt hxdist hyball
      exact hzero_outside _ (hball hmem)
    have hfd : fderiv ℝ F (x i) = 0 :=
      (hasFDerivAt_zero_of_eventually_const (𝕜 := ℝ) (F := ℝ) (0 : ℝ) hEq).fderiv
    simp [pderiv, F, hfd]
  have hline_zero_ae : ∀ (i : Fin n) (a : Fin d),
      ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        x ∉ tsupport K →
          lineDeriv ℝ K x (Pi.single i (Pi.single a (1 : ℝ))) = 0 := by
    intro i a
    filter_upwards [hDK, hDK_eq_lineDeriv_ae i a] with x hdx hEq hxS
    rw [← hEq]
    rw [hdx i a]
    exact hpderiv_zero_outside x hxS i a
  have hDK_int : ∀ (i : Fin n) (a : Fin d),
      Integrable (fun x : Fin n → DataSpace d => DK x i a)
        (volume : Measure (Fin n → DataSpace d)) := by
    intro i a
    let I : (Fin n → DataSpace d) → ℝ :=
      fun x => lineDeriv ℝ K x (Pi.single i (Pi.single a (1 : ℝ)))
    have hI_meas' : AEStronglyMeasurable I (volume : Measure (Fin n → DataSpace d)) :=
      hline_meas i a
    have hI_bound : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        |I x| ≤ (C : ℝ) := by
      filter_upwards [hDK_eq_lineDeriv_ae i a, hDK_bound_ae] with x hEq hB
      rw [show I x = DK x i a from hEq.symm]
      exact hB i a
    have hS_meas : MeasurableSet (tsupport K) := hK_comp.isClosed.measurableSet
    have hS_lt_top : (volume : Measure (Fin n → DataSpace d)) (tsupport K) < ⊤ :=
      hK_comp.measure_lt_top
    haveI : IsFiniteMeasure ((volume : Measure (Fin n → DataSpace d)).restrict (tsupport K)) := by
      constructor
      simpa [Measure.restrict_apply_univ] using hS_lt_top
    have hI_intOn : IntegrableOn I (tsupport K)
        (volume : Measure (Fin n → DataSpace d)) := by
      refine MeasureTheory.Integrable.of_bound ?_ (C : ℝ) ?_
      · exact hI_meas'.restrict
      · exact MeasureTheory.ae_restrict_of_ae hI_bound
    have hI_ind_int : Integrable ((tsupport K).indicator I)
        (volume : Measure (Fin n → DataSpace d)) :=
      (MeasureTheory.integrable_indicator_iff hS_meas).2 hI_intOn
    have hI_ind_eq : I =ᵐ[volume] (tsupport K).indicator I := by
      filter_upwards [hline_zero_ae i a] with x hx
      by_cases hxS : x ∈ tsupport K
      · rw [Set.indicator_of_mem hxS]
      · simp [I, Set.indicator, hxS, hx hxS]
    have hI_int : Integrable I (volume : Measure (Fin n → DataSpace d)) :=
      hI_ind_int.congr hI_ind_eq.symm
    exact hI_int.congr (hDK_eq_lineDeriv_ae i a).symm
  let φ : ℕ → (Fin n → DataSpace d) → ℝ :=
    fun m x => ∫ w : Fin n → DataSpace d, K (x - w) * ρ m w ∂volume
  have hφ_reg : ∀ m : ℕ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ m) ∧
      HasCompactSupport (φ m) ∧
      ∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d => φ m (Function.update x i y)) (x i) a =
          ∫ w : Fin n → DataSpace d, DK (x - w) i a * ρ m w ∂volume := by
    intro m
    exact convolution_smooth_compact_slice_deriv_e725c6c6 d n hn K hK_lip hK_comp DK hDK
      (ρ m) ⟨hρ_smooth m, hρ_supp m⟩ (φ m) (by intro x; rfl)
  have hφ_bound_all : ∀ (x : Fin n → DataSpace d) (m : ℕ), |φ m x| ≤ M := by
    intro x m
    let f : (Fin n → DataSpace d) → ℝ := fun w => K (x - w) * ρ m w
    have hρ_cont : Continuous (ρ m) := (hρ_smooth m).continuous
    have hKcomp_cont : Continuous (fun w : Fin n → DataSpace d => K (x - w)) :=
      hK_cont.comp (continuous_const.sub continuous_id)
    have hf_cont : Continuous f := hKcomp_cont.mul hρ_cont
    have hf_meas : AEStronglyMeasurable f (volume : Measure (Fin n → DataSpace d)) :=
      hf_cont.aestronglyMeasurable
    have hmain_int : Integrable (fun w : Fin n → DataSpace d => M * ρ m w) volume :=
      (hρ_int m).const_mul M
    have hf_int : Integrable f (volume : Measure (Fin n → DataSpace d)) := by
      refine MeasureTheory.Integrable.mono' hmain_int hf_meas ?_
      filter_upwards with w
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (hρ_nonneg m w)]
      exact mul_le_mul_of_nonneg_right (hK_bound (x - w)) (hρ_nonneg m w)
    have hle : ∫ w : Fin n → DataSpace d, ‖f w‖ ∂volume ≤
        ∫ w : Fin n → DataSpace d, M * ρ m w ∂volume := by
      refine MeasureTheory.integral_mono hf_int.norm hmain_int ?_
      intro w
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (hρ_nonneg m w)]
      exact mul_le_mul_of_nonneg_right (hK_bound (x - w)) (hρ_nonneg m w)
    change |∫ w : Fin n → DataSpace d, f w ∂volume| ≤ M
    calc
      |∫ w : Fin n → DataSpace d, f w ∂volume|
          = ‖∫ w : Fin n → DataSpace d, f w ∂volume‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ w : Fin n → DataSpace d, ‖f w‖ ∂volume :=
            MeasureTheory.norm_integral_le_integral_norm f
      _ ≤ ∫ w : Fin n → DataSpace d, M * ρ m w ∂volume := hle
      _ = M * ∫ w : Fin n → DataSpace d, ρ m w ∂volume :=
            MeasureTheory.integral_const_mul M (ρ m)
      _ = M := by rw [hρ_mass m, mul_one]
  have hDK_bound_trans : ∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      ∀ᵐ w ∂(volume : Measure (Fin n → DataSpace d)), |DK (x - w) i a| ≤ (C : ℝ) := by
    intro x i a
    let hmp := MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant
      (volume : Measure (Fin n → DataSpace d)) x
    have hbound_i : ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
        |DK z i a| ≤ (C : ℝ) := by
      filter_upwards [hDK_bound_ae] with z hz
      exact hz i a
    have hN0 : (volume : Measure (Fin n → DataSpace d))
        {z : Fin n → DataSpace d | ¬ |DK z i a| ≤ (C : ℝ)} = 0 :=
      (MeasureTheory.ae_iff).1 hbound_i
    have hpre := hmp.preimage_null hN0
    rw [MeasureTheory.ae_iff]
    simpa using hpre
  have hderiv_bound_all : ∀ (x : Fin n → DataSpace d) (m : ℕ) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => φ m (Function.update x i y)) (x i) a| ≤ (C : ℝ) := by
    intro x m i a
    rw [(hφ_reg m).2.2 x i a]
    let g : (Fin n → DataSpace d) → ℝ := fun w => DK (x - w) i a * ρ m w
    let hmp := MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant
      (volume : Measure (Fin n → DataSpace d)) x
    have hg_meas : AEStronglyMeasurable g (volume : Measure (Fin n → DataSpace d)) := by
      dsimp [g]
      exact (MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving
        (f := fun w : Fin n → DataSpace d => x - w)
        (g := fun z : Fin n → DataSpace d => DK z i a)
        (hDK_int i a).aestronglyMeasurable hmp).mul
        (hρ_int m).aestronglyMeasurable
    have hdom_int : Integrable (fun w : Fin n → DataSpace d => (C : ℝ) * ρ m w) volume :=
      (hρ_int m).const_mul (C : ℝ)
    have hg_int : Integrable g (volume : Measure (Fin n → DataSpace d)) := by
      refine MeasureTheory.Integrable.mono' hdom_int hg_meas ?_
      filter_upwards [hDK_bound_trans x i a] with w hw
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (hρ_nonneg m w)]
      exact mul_le_mul_of_nonneg_right hw (hρ_nonneg m w)
    have hle : ∫ w : Fin n → DataSpace d, ‖g w‖ ∂volume ≤
        ∫ w : Fin n → DataSpace d, (C : ℝ) * ρ m w ∂volume := by
      refine MeasureTheory.integral_mono_ae hg_int.norm hdom_int ?_
      filter_upwards [hDK_bound_trans x i a] with w hw
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (hρ_nonneg m w)]
      exact mul_le_mul_of_nonneg_right hw (hρ_nonneg m w)
    change |∫ w : Fin n → DataSpace d, g w ∂volume| ≤ (C : ℝ)
    calc
      |∫ w : Fin n → DataSpace d, g w ∂volume|
          = ‖∫ w : Fin n → DataSpace d, g w ∂volume‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ w : Fin n → DataSpace d, ‖g w‖ ∂volume :=
            MeasureTheory.norm_integral_le_integral_norm g
      _ ≤ ∫ w : Fin n → DataSpace d, (C : ℝ) * ρ m w ∂volume := hle
      _ = (C : ℝ) * ∫ w : Fin n → DataSpace d, ρ m w ∂volume :=
            MeasureTheory.integral_const_mul (C : ℝ) (ρ m)
      _ = (C : ℝ) := by rw [hρ_mass m, mul_one]
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (hφ_reg m).1
  · intro m
    exact (hφ_reg m).2.1
  · obtain ⟨N, hN, hconv⟩ := hρ_ae K hK_int
    have hNae : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), x ∉ N := by
      rw [MeasureTheory.ae_iff]
      simpa using hN
    filter_upwards [hNae] with x hx
    simpa [φ] using hconv x hx
  · intro i a
    obtain ⟨N, hN, hconv⟩ := hρ_ae (fun z : Fin n → DataSpace d => DK z i a) (hDK_int i a)
    have hNae : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), x ∉ N := by
      rw [MeasureTheory.ae_iff]
      simpa using hN
    filter_upwards [hNae] with x hx
    have hseq :
        (fun m : ℕ => pderiv (fun y : DataSpace d => φ m (Function.update x i y)) (x i) a) =
        (fun m : ℕ => ∫ w : Fin n → DataSpace d, DK (x - w) i a * ρ m w ∂volume) := by
      funext m
      exact (hφ_reg m).2.2 x i a
    rw [hseq]
    exact hconv x hx
  · refine ⟨M, hM_nonneg, ?_⟩
    filter_upwards with x m
    exact hφ_bound_all x m
  · intro i a
    refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
    filter_upwards with x m
    exact hderiv_bound_all x m i a
  /- @proof-region region.target-node.session.9bab75dc5070ba42 end -/

end Statlib.Imported

