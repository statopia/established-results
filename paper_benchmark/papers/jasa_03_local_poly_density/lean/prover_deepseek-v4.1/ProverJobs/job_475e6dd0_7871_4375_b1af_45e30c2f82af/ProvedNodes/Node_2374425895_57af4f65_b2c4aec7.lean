import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ExternalNodes.Node_6541b493aae199e08410

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem quadratic_variance_form_positivity_57af4f65 : ∀ (f : ℝ) (hf : 0 < f)
    (p : ℕ) (hp : 1 ≤ p)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (I : Set ℝ)
    (hI : I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (0 : ℝ) 1 ∨
      I = Set.Icc (-1 : ℝ) (0 : ℝ))
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hA_def : A = fun (i : Fin (p + 1)) (j : Fin (p + 1)) =>
      f * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u)
    (hA_pos : Matrix.PosDef A)
    (q : Fin (p + 1) → ℝ)
    (hq_def : q = (A⁻¹).mulVec (slopeSelector p))
    (B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hB_def : B = fun (i : Fin (p + 1)) (j : Fin (p + 1)) =>
      f ^ 3 * ∫ u in I, ∫ v in I,
        min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v)
    (V : ℝ)
    (hV_def : V = (Finset.univ.sum fun i : Fin (p + 1) => q i * (B.mulVec q) i) ∧
      V = (Finset.univ.sum fun i : Fin (p + 1) =>
        Finset.univ.sum fun j : Fin (p + 1) => q i * B i j * q j)),
    0 < V := by
  /- @proof-region region.target-node.session.da6ba9afa8d3d569 begin -/
  intro f hf p hp K hK_nonneg hK_cont hK_support I hI A hA_def hA_pos
    q hq_def B hB_def V hV_def
  classical
  have hA : ∀ i j : Fin (p + 1),
      A i j = f * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u := by
    intro i j
    rw [hA_def]
  let g : ℝ → ℝ :=
    I.indicator (fun u : ℝ => (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)
  have hAq : A.mulVec q = slopeSelector p := by
    have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (ne_of_gt hA_pos.det_pos)
    rw [hq_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]
    simp
  have hI_meas : MeasurableSet I := by
    rcases hI with rfl | rfl | rfl <;> simp
  have hI_subset : I ⊆ Set.Icc (-1 : ℝ) 1 := by
    rcases hI with rfl | rfl | rfl <;>
      intro x hx <;> simp only [Set.mem_Icc] at hx ⊢ <;> constructor <;> linarith
  have hI_compact : IsCompact I := by
    rcases hI with rfl | rfl | rfl <;> exact isCompact_Icc
  have hpoly_cont : Continuous (fun u : ℝ =>
      (∑ j : Fin (p + 1), q j * u ^ (j : ℕ))) := by
    refine continuous_finset_sum Finset.univ (fun j _ => ?_)
    exact continuous_const.mul (continuous_id.pow _)
  have hf0_cont_I : ContinuousOn (fun u : ℝ =>
      (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u) I :=
    (hpoly_cont.continuousOn.mul hK_cont).mono hI_subset
  have hg_int : Integrable g volume := by
    have hprod_int : IntegrableOn (fun u : ℝ =>
        (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u) I volume :=
      hf0_cont_I.integrableOn_compact hI_compact
    rw [show g = I.indicator (fun u : ℝ =>
      (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u) from rfl,
      MeasureTheory.integrable_indicator_iff hI_meas]
    exact hprod_int
  have hg_mul_pow_int : ∀ k : ℕ, Integrable (fun u : ℝ => u ^ k * g u) volume := by
    intro k
    have hcont : ContinuousOn (fun u : ℝ => u ^ k *
        ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)) I :=
      (continuous_id.pow k).continuousOn.mul hf0_cont_I
    have hInt : IntegrableOn (fun u : ℝ => u ^ k *
        ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)) I volume :=
      hcont.integrableOn_compact hI_compact
    rw [show (fun u : ℝ => u ^ k * g u) = I.indicator (fun u : ℝ => u ^ k *
        ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)) by
          funext u
          by_cases hu : u ∈ I <;> simp [g, hu],
      MeasureTheory.integrable_indicator_iff hI_meas]
    exact hInt
  have hg_supp : Function.support g ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    have hxI : x ∈ I := by
      by_contra hxnot
      have h0 : g x = 0 := by simp [g, hxnot]
      exact hx h0
    exact hI_subset hxI
  have h_poly_int : ∀ k : Fin (p + 1),
      f * ∫ u in I, u ^ (k : ℕ) * g u = slopeSelector p k := by
    intro k
    have hterm_int : ∀ j : Fin (p + 1),
        IntegrableOn (fun u : ℝ => q j * (u ^ ((k : ℕ) + (j : ℕ)) * K u)) I volume := by
      intro j
      have hpow : Continuous fun u : ℝ => u ^ ((k : ℕ) + (j : ℕ)) :=
        continuous_id.pow _
      have hcont : ContinuousOn (fun u : ℝ =>
          q j * (u ^ ((k : ℕ) + (j : ℕ)) * K u)) I :=
        continuousOn_const.mul (hpow.continuousOn.mul (hK_cont.mono hI_subset))
      exact hcont.integrableOn_compact hI_compact
    have hcongr : (fun u : ℝ => u ^ (k : ℕ) * g u) =ᵐ[volume.restrict I]
        (fun u : ℝ => ∑ j : Fin (p + 1),
          q j * (u ^ ((k : ℕ) + (j : ℕ)) * K u)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hI_meas] with u hu
      have hgu : g u = (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u := by
        simp [g, hu]
      rw [hgu, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    have hint_eq :
        ∫ u in I, u ^ (k : ℕ) * g u =
          ∑ j : Fin (p + 1),
            q j * ∫ u in I, u ^ ((k : ℕ) + (j : ℕ)) * K u := by
      rw [MeasureTheory.integral_congr_ae hcongr]
      rw [MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hterm_int j)]
      simp_rw [MeasureTheory.integral_const_mul]
    calc
      f * ∫ u in I, u ^ (k : ℕ) * g u
          = ∑ j : Fin (p + 1),
              (f * ∫ u in I, u ^ ((k : ℕ) + (j : ℕ)) * K u) * q j := by
            rw [hint_eq, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin (p + 1), A k j * q j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hA k j]
      _ = (A.mulVec q) k := by simp [Matrix.mulVec, dotProduct]
      _ = slopeSelector p k := by rw [congrFun hAq k]
  have hk0 : f * ∫ u in I, g u = 0 := by
    have h := h_poly_int ⟨0, Nat.zero_lt_succ p⟩
    simpa [slopeSelector] using h
  have hI_g_zero : ∫ u in I, g u = 0 :=
    (mul_eq_zero.mp hk0).resolve_left hf.ne'
  have hg_total : ∫ u : ℝ, g u = 0 := by
    have htotal_eq : ∫ u : ℝ, g u = ∫ u in I, g u := by
      rw [show g = I.indicator (fun u : ℝ =>
          (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u) from rfl,
        MeasureTheory.integral_indicator hI_meas]
      exact MeasureTheory.setIntegral_congr_fun hI_meas
        (fun u hu => by simp [g, hu])
    rw [htotal_eq, hI_g_zero]
  have hk1 : f * ∫ u in I, u * g u = 1 := by
    have h := h_poly_int ⟨1, by omega⟩
    simpa [slopeSelector] using h
  have hI_u_g : ∫ u in I, u * g u = 1 / f :=
    (eq_div_iff hf.ne').2 (by rw [mul_comm, hk1])
  have hg_moment : ∫ u : ℝ, u * g u = 1 / f := by
    have h_indicator : (fun u : ℝ => u * g u) =
        I.indicator (fun u : ℝ =>
          u * ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)) := by
      funext u
      by_cases hu : u ∈ I <;> simp [g, hu]
    calc
      ∫ u : ℝ, u * g u
          = ∫ u : ℝ, I.indicator (fun u : ℝ =>
              u * ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u)) u := by
            rw [h_indicator]
      _ = ∫ u in I,
            u * ((∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u) :=
            MeasureTheory.integral_indicator hI_meas
      _ = ∫ u in I, u * g u :=
            MeasureTheory.setIntegral_congr_fun hI_meas
              (fun u hu => by simp [g, hu])
      _ = 1 / f := hI_u_g
  have hg_ne_ae : ¬ (∀ᵐ u ∂volume, g u = 0) := by
    intro hzero
    have hzero_moment : (fun u : ℝ => u * g u) =ᵐ[volume] (fun _ : ℝ => 0) := by
      filter_upwards [hzero] with u hu
      simp [hu]
    have hzero_int : ∫ u : ℝ, u * g u = 0 := by
      rw [MeasureTheory.integral_congr_ae hzero_moment]
      simp
    rw [hg_moment] at hzero_int
    exact (div_ne_zero one_ne_zero hf.ne') hzero_int
  have hV_min :
      (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        q i * (f ^ 3 * ∫ u in I, ∫ v in I,
          min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) * q j) =
      f ^ 3 * ∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v := by
    let f0 : ℝ → ℝ := fun u : ℝ =>
      (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u
    have hf0_cont : ContinuousOn f0 I := hf0_cont_I
    have hI_prod_meas : MeasurableSet (I ×ˢ I) := hI_meas.prod hI_meas
    have hI_prod_compact : IsCompact (I ×ˢ I) := hI_compact.prod hI_compact
    have h_total_restrict :
        (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v) =
        ∫ u in I, ∫ v in I, min u v * f0 u * f0 v := by
      have hinner : ∀ u : ℝ,
          (∫ v : ℝ, min u v * g u * g v) =
            g u * ∫ v in I, min u v * f0 v := by
        intro u
        have hv_eq : (∫ v : ℝ, min u v * g v) =
            ∫ v in I, min u v * f0 v := by
          have h_ind : (fun v : ℝ => min u v * g v) =
              I.indicator (fun v : ℝ => min u v * f0 v) := by
            funext v
            by_cases hv : v ∈ I <;> simp [g, f0, hv]
          rw [h_ind, MeasureTheory.integral_indicator hI_meas]
        rw [show (fun v : ℝ => min u v * g u * g v) =
            (fun v : ℝ => g u * (min u v * g v)) by
          funext v
          ring]
        rw [MeasureTheory.integral_const_mul, hv_eq]
      have houter :
          (fun u : ℝ => g u * ∫ v in I, min u v * f0 v) =
            I.indicator (fun u : ℝ => f0 u * ∫ v in I, min u v * f0 v) := by
        funext u
        by_cases hu : u ∈ I <;> simp [g, f0, hu]
      calc
        (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v)
            = ∫ u : ℝ, g u * ∫ v in I, min u v * f0 v := by
              rw [show (fun u : ℝ => ∫ v : ℝ, min u v * g u * g v) =
                  (fun u : ℝ => g u * ∫ v in I, min u v * f0 v) by
                funext u
                exact hinner u]
        _ = ∫ u : ℝ,
              I.indicator (fun u : ℝ => f0 u * ∫ v in I, min u v * f0 v) u := by
              rw [houter]
        _ = ∫ u in I, f0 u * ∫ v in I, min u v * f0 v :=
              MeasureTheory.integral_indicator hI_meas
        _ = ∫ u in I, ∫ v in I, min u v * f0 u * f0 v := by
              apply MeasureTheory.setIntegral_congr_fun hI_meas
              intro u _
              change f0 u * ∫ v in I, min u v * f0 v =
                ∫ v in I, min u v * f0 u * f0 v
              rw [show (∫ v in I, min u v * f0 u * f0 v) =
                  ∫ v in I, f0 u * (min u v * f0 v) by
                apply MeasureTheory.setIntegral_congr_fun hI_meas
                intro v _
                ring]
              rw [MeasureTheory.integral_const_mul]
    let core : Fin (p + 1) → Fin (p + 1) → ℝ × ℝ → ℝ :=
      fun i j z => min z.1 z.2 * z.1 ^ (i : ℕ) * z.2 ^ (j : ℕ) * K z.1 * K z.2
    let term : Fin (p + 1) → Fin (p + 1) → ℝ × ℝ → ℝ :=
      fun i j z => q i * core i j z * q j
    have h_expand : ∀ z : ℝ × ℝ,
        min z.1 z.2 * f0 z.1 * f0 z.2 =
          ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), term i j z := by
      intro z
      have h1 : min z.1 z.2 * f0 z.1 * f0 z.2 =
          (∑ i : Fin (p + 1), q i * z.1 ^ (i : ℕ)) *
            (∑ j : Fin (p + 1), q j * z.2 ^ (j : ℕ)) *
            (min z.1 z.2 * K z.1 * K z.2) := by
        simp only [f0]
        ring
      rw [h1, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, core]
      ring
    have hminc : ContinuousOn (fun z : ℝ × ℝ => min z.1 z.2) (I ×ˢ I) :=
      (continuous_fst.min continuous_snd).continuousOn
    have hK1c : ContinuousOn (fun z : ℝ × ℝ => K z.1) (I ×ˢ I) :=
      (hK_cont.mono hI_subset).comp continuous_fst.continuousOn
        (fun z hz => hz.1)
    have hK2c : ContinuousOn (fun z : ℝ × ℝ => K z.2) (I ×ˢ I) :=
      (hK_cont.mono hI_subset).comp continuous_snd.continuousOn
        (fun z hz => hz.2)
    have hcore_cont : ∀ i j : Fin (p + 1),
        ContinuousOn (core i j) (I ×ˢ I) := by
      intro i j
      have hpow1 : ContinuousOn (fun z : ℝ × ℝ => z.1 ^ (i : ℕ)) (I ×ˢ I) :=
        (continuous_fst.pow _).continuousOn
      have hpow2 : ContinuousOn (fun z : ℝ × ℝ => z.2 ^ (j : ℕ)) (I ×ˢ I) :=
        (continuous_snd.pow _).continuousOn
      exact (((hminc.mul hpow1).mul hpow2).mul hK1c).mul hK2c
    have hcore_int : ∀ i j : Fin (p + 1),
        IntegrableOn (core i j) (I ×ˢ I) (volume.prod volume) := by
      intro i j
      exact (hcore_cont i j).integrableOn_compact hI_prod_compact
    have hterm_int : ∀ i j : Fin (p + 1),
        Integrable (term i j) ((volume.prod volume).restrict (I ×ˢ I)) := by
      intro i j
      have hcont : ContinuousOn (term i j) (I ×ˢ I) := by
        change ContinuousOn (fun z : ℝ × ℝ =>
          q i * core i j z * q j) (I ×ˢ I)
        exact (continuousOn_const.mul (hcore_cont i j)).mul continuousOn_const
      exact hcont.integrableOn_compact hI_prod_compact
    have hterm_setint : ∀ i j : Fin (p + 1),
        (∫ z in I ×ˢ I, term i j z ∂(volume.prod volume)) =
          q i * (∫ z in I ×ˢ I, core i j z ∂(volume.prod volume)) * q j := by
      intro i j
      have hfin : (fun z : ℝ × ℝ => term i j z) =
          fun z : ℝ × ℝ => (q i * q j) * core i j z := by
        funext z
        simp only [term]
        ring
      rw [hfin, MeasureTheory.integral_const_mul]
      ring
    have hcore_iter : ∀ i j : Fin (p + 1),
        (∫ z in I ×ˢ I, core i j z ∂(volume.prod volume)) =
          ∫ u in I, ∫ v in I,
            min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v := by
      intro i j
      exact MeasureTheory.setIntegral_prod (core i j) (hcore_int i j)
    have hf0_fst : ContinuousOn (fun z : ℝ × ℝ => f0 z.1) (I ×ˢ I) :=
      hf0_cont.comp continuous_fst.continuousOn (fun z hz => hz.1)
    have hf0_snd : ContinuousOn (fun z : ℝ × ℝ => f0 z.2) (I ×ˢ I) :=
      hf0_cont.comp continuous_snd.continuousOn (fun z hz => hz.2)
    have hF_cont : ContinuousOn (fun z : ℝ × ℝ =>
        min z.1 z.2 * f0 z.1 * f0 z.2) (I ×ˢ I) :=
      (hminc.mul hf0_fst).mul hf0_snd
    have hF_int : IntegrableOn (fun z : ℝ × ℝ =>
        min z.1 z.2 * f0 z.1 * f0 z.2) (I ×ˢ I) (volume.prod volume) :=
      hF_cont.integrableOn_compact hI_prod_compact
    have h_iter_setint :
        (∫ u in I, ∫ v in I, min u v * f0 u * f0 v) =
          ∫ z in I ×ˢ I,
            min z.1 z.2 * f0 z.1 * f0 z.2 ∂(volume.prod volume) :=
      (MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ =>
        min z.1 z.2 * f0 z.1 * f0 z.2) hF_int).symm
    have hprod_setint :
        (∫ z in I ×ˢ I,
            min z.1 z.2 * f0 z.1 * f0 z.2 ∂(volume.prod volume)) =
          ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            q i * (∫ u in I, ∫ v in I,
              min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) * q j := by
      have hfunction : (fun z : ℝ × ℝ =>
          min z.1 z.2 * f0 z.1 * f0 z.2) =
            fun z : ℝ × ℝ => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), term i j z := by
        funext z
        exact h_expand z
      rw [hfunction]
      rw [MeasureTheory.integral_finset_sum Finset.univ
        (fun i _ => MeasureTheory.integrable_finset_sum Finset.univ
          (fun j _ => hterm_int i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [MeasureTheory.integral_finset_sum Finset.univ
        (fun j _ => hterm_int i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hterm_setint i j, hcore_iter i j]
    have hsum_factor :
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          q i * (f ^ 3 * ∫ u in I, ∫ v in I,
            min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) * q j) =
        f ^ 3 * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          q i * (∫ u in I, ∫ v in I,
            min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) * q j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h_total_restrict, h_iter_setint, hprod_setint]
    exact hsum_factor
  have hmin_abs :
      (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v) =
      -(1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v := by
    let f0 : ℝ → ℝ := fun u : ℝ =>
      (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) * K u
    have hf0_cont : ContinuousOn f0 I := hf0_cont_I
    have hI_prod_meas : MeasurableSet (I ×ˢ I) := hI_meas.prod hI_meas
    have hI_prod_compact : IsCompact (I ×ˢ I) := hI_compact.prod hI_compact
    have hf0_fst : ContinuousOn (fun z : ℝ × ℝ => f0 z.1) (I ×ˢ I) :=
      hf0_cont.comp continuous_fst.continuousOn (fun z hz => hz.1)
    have hf0_snd : ContinuousOn (fun z : ℝ × ℝ => f0 z.2) (I ×ˢ I) :=
      hf0_cont.comp continuous_snd.continuousOn (fun z hz => hz.2)
    have habs_cont : ContinuousOn (fun z : ℝ × ℝ => |z.1 - z.2|) (I ×ˢ I) :=
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousOn
    have habs_kernel_cont : ContinuousOn (fun z : ℝ × ℝ =>
        |z.1 - z.2| * f0 z.1 * f0 z.2) (I ×ˢ I) :=
      (habs_cont.mul hf0_fst).mul hf0_snd
    have habs_ind_int : IntegrableOn (fun z : ℝ × ℝ =>
        |z.1 - z.2| * f0 z.1 * f0 z.2) (I ×ˢ I) (volume.prod volume) :=
      habs_kernel_cont.integrableOn_compact hI_prod_compact
    have habs_prod : Integrable (fun z : ℝ × ℝ =>
        |z.1 - z.2| * g z.1 * g z.2) (volume.prod volume) := by
      have h_eq : (fun z : ℝ × ℝ => |z.1 - z.2| * g z.1 * g z.2) =
          (I ×ˢ I).indicator (fun z : ℝ × ℝ =>
            |z.1 - z.2| * f0 z.1 * f0 z.2) := by
        funext z
        have hz : z ∈ I ×ˢ I ↔ z.1 ∈ I ∧ z.2 ∈ I := by simp
        by_cases h1 : z.1 ∈ I <;> by_cases h2 : z.2 ∈ I <;>
          simp [g, f0, h1, h2, hz]
      rw [h_eq, MeasureTheory.integrable_indicator_iff hI_prod_meas]
      exact habs_ind_int
    have hu_prod : Integrable (fun z : ℝ × ℝ =>
        z.1 * g z.1 * g z.2) (volume.prod volume) := by
      have hcont : ContinuousOn (fun z : ℝ × ℝ =>
          z.1 * f0 z.1 * f0 z.2) (I ×ˢ I) :=
        (continuous_fst.continuousOn.mul hf0_fst).mul hf0_snd
      have hInt : IntegrableOn (fun z : ℝ × ℝ =>
          z.1 * f0 z.1 * f0 z.2) (I ×ˢ I) (volume.prod volume) :=
        hcont.integrableOn_compact hI_prod_compact
      have h_eq : (fun z : ℝ × ℝ => z.1 * g z.1 * g z.2) =
          (I ×ˢ I).indicator (fun z : ℝ × ℝ =>
            z.1 * f0 z.1 * f0 z.2) := by
        funext z
        have hz : z ∈ I ×ˢ I ↔ z.1 ∈ I ∧ z.2 ∈ I := by simp
        by_cases h1 : z.1 ∈ I <;> by_cases h2 : z.2 ∈ I <;>
          simp [g, f0, h1, h2, hz]
      rw [h_eq, MeasureTheory.integrable_indicator_iff hI_prod_meas]
      exact hInt
    have hv_prod : Integrable (fun z : ℝ × ℝ =>
        z.2 * g z.1 * g z.2) (volume.prod volume) := by
      have hcont : ContinuousOn (fun z : ℝ × ℝ =>
          z.2 * f0 z.1 * f0 z.2) (I ×ˢ I) :=
        (continuous_snd.continuousOn.mul hf0_fst).mul hf0_snd
      have hInt : IntegrableOn (fun z : ℝ × ℝ =>
          z.2 * f0 z.1 * f0 z.2) (I ×ˢ I) (volume.prod volume) :=
        hcont.integrableOn_compact hI_prod_compact
      have h_eq : (fun z : ℝ × ℝ => z.2 * g z.1 * g z.2) =
          (I ×ˢ I).indicator (fun z : ℝ × ℝ =>
            z.2 * f0 z.1 * f0 z.2) := by
        funext z
        have hz : z ∈ I ×ˢ I ↔ z.1 ∈ I ∧ z.2 ∈ I := by simp
        by_cases h1 : z.1 ∈ I <;> by_cases h2 : z.2 ∈ I <;>
          simp [g, f0, h1, h2, hz]
      rw [h_eq, MeasureTheory.integrable_indicator_iff hI_prod_meas]
      exact hInt
    have huv_prod : Integrable (fun z : ℝ × ℝ =>
        (z.1 + z.2) * g z.1 * g z.2) (volume.prod volume) := by
      have hfun : (fun z : ℝ × ℝ => (z.1 + z.2) * g z.1 * g z.2) =
          fun z : ℝ × ℝ => z.1 * g z.1 * g z.2 + z.2 * g z.1 * g z.2 := by
        funext z
        ring
      rw [hfun]
      simpa only [Pi.add_apply] using hu_prod.add hv_prod
    have hu_val : ∫ z : ℝ × ℝ, z.1 * g z.1 * g z.2 ∂(volume.prod volume) = 0 := by
      rw [MeasureTheory.integral_prod (fun z : ℝ × ℝ =>
        z.1 * g z.1 * g z.2) hu_prod]
      have hinner : ∀ u : ℝ, ∫ v : ℝ, u * g u * g v = 0 := by
        intro u
        rw [MeasureTheory.integral_const_mul, hg_total, mul_zero]
      simp_rw [hinner]
      simp
    have hv_val : ∫ z : ℝ × ℝ, z.2 * g z.1 * g z.2 ∂(volume.prod volume) = 0 := by
      rw [MeasureTheory.integral_prod (fun z : ℝ × ℝ =>
        z.2 * g z.1 * g z.2) hv_prod]
      have hinner : ∀ u : ℝ, ∫ v : ℝ, v * g u * g v = g u * (1 / f) := by
        intro u
        rw [show (fun v : ℝ => v * g u * g v) = (fun v : ℝ => g u * (v * g v)) by
          funext v
          ring]
        rw [MeasureTheory.integral_const_mul, hg_moment]
      simp_rw [hinner]
      rw [show (fun u : ℝ => g u * (1 / f)) = (fun u : ℝ => (1 / f) * g u) by
        funext u
        ring]
      rw [MeasureTheory.integral_const_mul, hg_total]
      simp
    have huv_val : ∫ z : ℝ × ℝ,
        (z.1 + z.2) * g z.1 * g z.2 ∂(volume.prod volume) = 0 := by
      have hfun : (fun z : ℝ × ℝ => (z.1 + z.2) * g z.1 * g z.2) =
          fun z : ℝ × ℝ => z.1 * g z.1 * g z.2 + z.2 * g z.1 * g z.2 := by
        funext z
        ring
      rw [hfun, MeasureTheory.integral_add hu_prod hv_prod, hu_val, hv_val, add_zero]
    have hmin_prod : Integrable (fun z : ℝ × ℝ =>
        min z.1 z.2 * g z.1 * g z.2) (volume.prod volume) := by
      have hfun : (fun z : ℝ × ℝ => min z.1 z.2 * g z.1 * g z.2) =
          fun z : ℝ × ℝ => (1 / 2 : ℝ) *
            (((z.1 + z.2) * g z.1 * g z.2) - |z.1 - z.2| * g z.1 * g z.2) := by
        funext z
        by_cases h : z.1 ≤ z.2
        · have habs : |z.1 - z.2| = -(z.1 - z.2) := abs_of_nonpos (sub_nonpos.mpr h)
          simp [min_eq_left h, habs]
          ring
        · have hle : z.2 ≤ z.1 := le_of_not_ge h
          have habs : |z.1 - z.2| = z.1 - z.2 := abs_of_nonneg (sub_nonneg.mpr hle)
          simp [min_eq_right hle, habs]
          ring
      rw [hfun]
      exact (MeasureTheory.Integrable.sub huv_prod habs_prod).const_mul (1 / 2 : ℝ)
    have hmin_prod_val : ∫ z : ℝ × ℝ,
        min z.1 z.2 * g z.1 * g z.2 ∂(volume.prod volume) =
        -(1 / 2 : ℝ) * ∫ z : ℝ × ℝ,
          |z.1 - z.2| * g z.1 * g z.2 ∂(volume.prod volume) := by
      have hfun : (fun z : ℝ × ℝ => min z.1 z.2 * g z.1 * g z.2) =
          fun z : ℝ × ℝ => (1 / 2 : ℝ) *
            (((z.1 + z.2) * g z.1 * g z.2) - |z.1 - z.2| * g z.1 * g z.2) := by
        funext z
        by_cases h : z.1 ≤ z.2
        · have habs : |z.1 - z.2| = -(z.1 - z.2) := abs_of_nonpos (sub_nonpos.mpr h)
          simp [min_eq_left h, habs]
          ring
        · have hle : z.2 ≤ z.1 := le_of_not_ge h
          have habs : |z.1 - z.2| = z.1 - z.2 := abs_of_nonneg (sub_nonneg.mpr hle)
          simp [min_eq_right hle, habs]
          ring
      rw [hfun, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub huv_prod habs_prod, huv_val, zero_sub]
      ring
    have hmin_iter : (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v) =
        ∫ z : ℝ × ℝ, min z.1 z.2 * g z.1 * g z.2 ∂(volume.prod volume) :=
      (MeasureTheory.integral_prod (fun z : ℝ × ℝ =>
        min z.1 z.2 * g z.1 * g z.2) hmin_prod).symm
    have habs_iter : (∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v) =
        ∫ z : ℝ × ℝ, |z.1 - z.2| * g z.1 * g z.2 ∂(volume.prod volume) :=
      (MeasureTheory.integral_prod (fun z : ℝ × ℝ =>
        |z.1 - z.2| * g z.1 * g z.2) habs_prod).symm
    calc
      (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v)
          = ∫ z : ℝ × ℝ, min z.1 z.2 * g z.1 * g z.2 ∂(volume.prod volume) :=
            hmin_iter
      _ = -(1 / 2 : ℝ) * ∫ z : ℝ × ℝ,
            |z.1 - z.2| * g z.1 * g z.2 ∂(volume.prod volume) :=
            hmin_prod_val
      _ = -(1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v := by
            rw [habs_iter]
  have hQ_pos :
      0 < (-(1 / 2 : ℝ)) * ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v := by
    let ghat : ℝ → ℂ := fun ξ : ℝ =>
      ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u))
    have hghat : ∀ ξ : ℝ, ghat ξ =
        ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u)) := fun _ => rfl
    rcases ExternalRevision_73201e3fa3882a65eeac08b6413cc4e6ffe99e2882d1841613000d4a167e342b.citation
        g hg_supp hg_int hg_total ghat hghat with
      ⟨c0, hc0, hQeq, hJ_nonneg, hQiff⟩
    exact hQiff.mpr hg_ne_ae
  have hB : ∀ i j : Fin (p + 1),
      B i j = f ^ 3 * ∫ u in I, ∫ v in I,
        min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v := by
    intro i j
    rw [hB_def]
  have hV_eq : V =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        q i * (f ^ 3 * ∫ u in I, ∫ v in I,
          min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) * q j := by
    rw [hV_def.2]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hB i j]
  rw [hV_eq, hV_min, hmin_abs]
  exact mul_pos (pow_pos hf 3) hQ_pos
  /- @proof-region region.target-node.session.da6ba9afa8d3d569 end -/

end Statlib.Imported

