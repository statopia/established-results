import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_611510191_d03d8999_35807c7e

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem clip_truncation_energy_tendsto_7dc13125 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : Measure (Fin n → DataSpace d))
    (hνfinite : IsFiniteMeasure ν)
    (hac : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (G : (Fin n → DataSpace d) → ℝ)
    (hG : LocallyLipschitz G)
    (henergy :
      ∫⁻ x, ENNReal.ofReal
        (lam * (G x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2)
        ∂ν < ⊤)
    (eps : ℝ) (heps : 0 < eps),
    ∃ M : ℝ, 0 < M ∧
      (let GM : (Fin n → DataSpace d) → ℝ :=
         fun x => max (-M) (min (G x) M)
       LocallyLipschitz GM ∧
       (∀ x, |GM x| ≤ M) ∧
       ∫⁻ x, ENNReal.ofReal
         (lam * (G x - GM x) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
             (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
              pderiv (fun y : DataSpace d => GM (Function.update x i y)) (x i) a) ^ 2)
         ∂ν < ENNReal.ofReal eps) := by
  /- @proof-region region.target-node.session.7d76afc4cd618920 begin -/
  intro d n hn lam hlam0 hlam1 ν hνfinite hac G hG henergy eps heps
  let X := Fin n → DataSpace d
  let T : ℝ → ℝ → ℝ := fun M t => max (-M) (min t M)
  let GM : ℝ → X → ℝ := fun M x => T M (G x)
  have hT_lip : ∀ M : ℝ, LipschitzWith 1 (T M) := by
    intro M
    have hmin : LipschitzWith 1 (fun t : ℝ => min t M) := by
      simpa using (LipschitzWith.id.min (LipschitzWith.const M))
    have hmax : LipschitzWith 1 (fun t : ℝ => max (-M) (min t M)) := by
      simpa using (LipschitzWith.const (-M)).max hmin
    simpa [T] using hmax
  have hGM_lip : ∀ M : ℝ, LocallyLipschitz (GM M) := by
    intro M
    exact ((hT_lip M).locallyLipschitz).comp hG
  have hGM_bound : ∀ (M : ℝ), 0 ≤ M → ∀ x, |GM M x| ≤ M := by
    intro M hM x
    have h1 : -M ≤ GM M x := le_max_left (-M) (min (G x) M)
    have h2 : GM M x ≤ M := by
      refine max_le ?_ (min_le_right _ _)
      linarith
    exact abs_le.mpr ⟨h1, h2⟩
  have hG_ae_diff : ∀ᵐ x ∂(volume : Measure X), DifferentiableAt ℝ G x := by
    have hk : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure X),
        x ∈ Metric.ball (0 : X) (k : ℝ) → DifferentiableAt ℝ G x := by
      intro k
      have hloc : LocallyLipschitzOn (Metric.closedBall (0 : X) (k : ℝ)) G :=
        hG.locallyLipschitzOn
      obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (ProperSpace.isCompact_closedBall (0 : X) (k : ℝ)) hloc
      have hR : ∀ᵐ x ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (k : ℝ)),
          DifferentiableWithinAt ℝ G (Metric.closedBall (0 : X) (k : ℝ)) x :=
        hC.ae_differentiableWithinAt measurableSet_closedBall
      have hR' : ∀ᵐ x ∂(volume : Measure X),
          x ∈ Metric.closedBall (0 : X) (k : ℝ) →
            DifferentiableWithinAt ℝ G (Metric.closedBall (0 : X) (k : ℝ)) x := by
        rwa [MeasureTheory.ae_restrict_iff' measurableSet_closedBall] at hR
      refine hR'.mono (fun x hx hxball => ?_)
      have hxclosed : x ∈ Metric.closedBall (0 : X) (k : ℝ) :=
        Metric.ball_subset_closedBall hxball
      exact (hx hxclosed).differentiableAt (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds hxball) Metric.ball_subset_closedBall)
    have hall : ∀ᵐ x ∂(volume : Measure X), ∀ k : ℕ,
        x ∈ Metric.ball (0 : X) (k : ℝ) → DifferentiableAt ℝ G x :=
      MeasureTheory.ae_all_iff.mpr hk
    refine hall.mono (fun x hx => ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    refine hx (k + 1) ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hk' : ‖x‖ < (k : ℝ) := hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    rw [this]
    linarith
  let Q : X → ℝ := fun x =>
    lam * (G x) ^ 2 +
      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
        (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2
  let E : ℕ → X → ℝ := fun k x =>
    lam * (G x - GM ((k : ℝ) + 1) x) ^ 2 +
      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
        (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
         pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2
  have hclip := clip_slice_deriv_ae_bound_measurable_d03d8999 hn ν hac G hG
  rcases hclip with ⟨hmeas_slice, hslice_eq, hclip_ae⟩
  have hF_meas : ∀ k : ℕ, AEMeasurable (fun x : X => ENNReal.ofReal (E k x)) ν := by
    intro k
    have hG_ae : AEMeasurable G ν := hG.continuous.measurable.aemeasurable
    have hGM_ae : AEMeasurable (GM ((k : ℝ) + 1)) ν :=
      (hGM_lip ((k : ℝ) + 1)).continuous.measurable.aemeasurable
    have hval_diff : AEMeasurable (fun x : X => G x - GM ((k : ℝ) + 1) x) ν :=
      hG_ae.sub hGM_ae
    have hval : AEMeasurable (fun x : X => (G x - GM ((k : ℝ) + 1) x) ^ 2) ν := by
      simpa [sq] using hval_diff.mul hval_diff
    have hinner : ∀ i : Fin n, AEMeasurable (fun x : X =>
        ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2) ν := by
      intro i
      let f : Fin d → X → ℝ := fun a x =>
        (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
         pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2
      have hf : ∀ a ∈ (Finset.univ : Finset (Fin d)), AEMeasurable (f a) ν := by
        intro a _
        have hGd : AEMeasurable (fun x : X =>
            pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ν :=
          hmeas_slice G hG i a
        have hMd : AEMeasurable (fun x : X =>
            pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ν :=
          hmeas_slice (GM ((k : ℝ) + 1)) (hGM_lip ((k : ℝ) + 1)) i a
        have hsub := hGd.sub hMd
        simpa [f, sq] using hsub.mul hsub
      have hsum_a : AEMeasurable (∑ a : Fin d, f a) ν :=
        Finset.aemeasurable_sum (Finset.univ : Finset (Fin d)) hf
      convert hsum_a using 1
      ext x
      simp [f, Finset.sum_apply]
    have hsum : AEMeasurable (fun x : X =>
        ∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2) ν := by
      let g : Fin n → X → ℝ := fun i x =>
        ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2
      have hg : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (g i) ν := by
        intro i _
        simpa [g] using hinner i
      have hsum_i : AEMeasurable (∑ i : Fin n, g i) ν :=
        Finset.aemeasurable_sum (Finset.univ : Finset (Fin n)) hg
      convert hsum_i using 1
      ext x
      simp [g, Finset.sum_apply]
    dsimp [E]
    exact ((hval.const_mul lam).add (hsum.const_mul (1 - lam))).ennreal_ofReal
  let F : ℕ → X → ENNReal := fun k x => ENNReal.ofReal (E k x)
  let B : X → ENNReal := fun x => ENNReal.ofReal (4 * Q x)
  have hQ_nonneg : ∀ x, 0 ≤ Q x := by
    intro x
    dsimp [Q]
    refine add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) ?_
    refine mul_nonneg (sub_nonneg.mpr hlam1) ?_
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))
  have sq_sub_le_four : ∀ {u v : ℝ}, |v| ≤ |u| → (u - v) ^ 2 ≤ 4 * u ^ 2 := by
    intro u v hv
    have htri : |u - v| ≤ |u| + |v| := by
      simpa [sub_eq_add_neg] using abs_add_le u (-v)
    have hle : |u - v| ≤ 2 * |u| := by linarith
    have hpow := pow_le_pow_left₀ (abs_nonneg (u - v)) hle 2
    have h1 : |u - v| ^ 2 = (u - v) ^ 2 := sq_abs _
    have h2 : (2 * |u|) ^ 2 = 4 * u ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    linarith
  have hGM_abs_le_G : ∀ (M : ℝ), 0 ≤ M → ∀ x, |GM M x| ≤ |G x| := by
    intro M hM x
    dsimp [GM, T]
    have hup : max (-M) (min (G x) M) ≤ |G x| := by
      refine max_le ?_ ?_
      · linarith [abs_nonneg (G x)]
      · exact (min_le_left (G x) M).trans (le_abs_self (G x))
    have hlow : -|G x| ≤ max (-M) (min (G x) M) := by
      by_cases h : M ≤ |G x|
      · exact (neg_le_neg h).trans (le_max_left _ _)
      · have hlt : |G x| < M := lt_of_not_ge h
        have htM : G x ≤ M := (le_abs_self (G x)).trans (le_of_lt hlt)
        have hmin : min (G x) M = G x := min_eq_left htM
        rw [hmin]
        exact (neg_abs_le (G x)).trans (le_max_right (-M) (G x))
    exact abs_le.mpr ⟨hlow, hup⟩
  have hE_le_Q : ∀ k : ℕ, ∀ᵐ x ∂ν, E k x ≤ 4 * Q x := by
    intro k
    refine hclip_ae.mono (fun x hx => ?_)
    have hM0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hval_sq : (G x - GM ((k : ℝ) + 1) x) ^ 2 ≤ 4 * (G x) ^ 2 :=
      sq_sub_le_four (hGM_abs_le_G ((k : ℝ) + 1) hM0 x)
    have hsum_a : ∀ i : Fin n,
        (∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2) ≤
        4 * ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2 := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      exact sq_sub_le_four (hx k i a).1
    have hsum_all :
        (∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2) ≤
        4 * ∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact hsum_a i
    have h1 := mul_le_mul_of_nonneg_left hval_sq hlam0
    have h2 := mul_le_mul_of_nonneg_left hsum_all (sub_nonneg.mpr hlam1)
    calc
      E k x = lam * (G x - GM ((k : ℝ) + 1) x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
             pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a) ^ 2 := rfl
      _ ≤ lam * (4 * (G x) ^ 2) +
          (1 - lam) * (4 * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2) :=
        add_le_add h1 h2
      _ = 4 * Q x := by
        dsimp [Q]
        ring
    -- placeholder for ENNReal transfer
  have hF_bound : ∀ k : ℕ, F k ≤ᵐ[ν] B := by
    intro k
    refine (hE_le_Q k).mono (fun x hx => ?_)
    exact ENNReal.ofReal_le_ofReal hx
  have hbound_finite : ∫⁻ x, B x ∂ν ≠ ⊤ := by
    have hB_eq : B = fun x => (4 : ENNReal) * ENNReal.ofReal (Q x) := by
      funext x
      dsimp [B]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [hB_eq, MeasureTheory.lintegral_const_mul' (4 : ENNReal) _ (by norm_num)]
    exact ne_of_lt (ENNReal.mul_lt_top (by norm_num) henergy)
  have hconv : ∀ᵐ x ∂ν,
      Filter.Tendsto (fun k : ℕ => F k x) Filter.atTop (nhds 0) := by
    refine hclip_ae.mono (fun x hx => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |G x|
    have hlarge : ∀ᶠ k : ℕ in Filter.atTop, |G x| < (k : ℝ) + 1 := by
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hzero : ∀ᶠ k : ℕ in Filter.atTop, F k x = 0 := by
      filter_upwards [hlarge] with k hk
      have hGM_eq : GM ((k : ℝ) + 1) x = G x := by
        dsimp [GM, T]
        have hgt : -((k : ℝ) + 1) ≤ G x := by
          have h1 : -|G x| ≤ G x := neg_abs_le (G x)
          linarith
        have hGle : G x ≤ (k : ℝ) + 1 := (le_abs_self (G x)).trans (le_of_lt hk)
        rw [min_eq_left hGle]
        exact max_eq_right hgt
      have hderiv_eq : ∀ i : Fin n, ∀ a : Fin d,
          pderiv (fun y : DataSpace d => GM ((k : ℝ) + 1) (Function.update x i y)) (x i) a =
          pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a := by
        intro i a
        have h := (hx k i a).2 hk
        simpa [GM, T] using h
      dsimp [F, E]
      rw [hGM_eq]
      simp [hderiv_eq]
    have hzero_symm : (fun _ : ℕ => (0 : ENNReal)) =ᶠ[Filter.atTop] (fun k : ℕ => F k x) := by
      filter_upwards [hzero] with k hk
      exact hk.symm
    exact (tendsto_const_nhds (x := (0 : ENNReal))).congr' hzero_symm
  have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence'
    (μ := ν) (F := F) (f := fun _ : X => (0 : ENNReal))
    B hF_meas hF_bound hbound_finite hconv
  have hlim0 : Filter.Tendsto (fun k : ℕ => ∫⁻ x, F k x ∂ν) Filter.atTop (nhds 0) := by
    simpa using hlim
  have heps_pos : (0 : ENNReal) < ENNReal.ofReal eps := ENNReal.ofReal_pos.mpr heps
  have hconst : Filter.Tendsto (fun _ : ℕ => ENNReal.ofReal eps) Filter.atTop
      (nhds (ENNReal.ofReal eps)) := tendsto_const_nhds
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (∫⁻ x, F k x ∂ν) < ENNReal.ofReal eps :=
    hlim0.eventually_lt hconst heps_pos
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  dsimp only
  constructor
  · simpa [GM, T] using hGM_lip ((K : ℝ) + 1)
  constructor
  · intro x
    simpa [GM, T] using hGM_bound ((K : ℝ) + 1) (by positivity) x
  · have hlt := hK K le_rfl
    simpa [F, E, GM, T] using hlt
  /- @proof-region region.target-node.session.7d76afc4cd618920 end -/

end Statlib.Imported

