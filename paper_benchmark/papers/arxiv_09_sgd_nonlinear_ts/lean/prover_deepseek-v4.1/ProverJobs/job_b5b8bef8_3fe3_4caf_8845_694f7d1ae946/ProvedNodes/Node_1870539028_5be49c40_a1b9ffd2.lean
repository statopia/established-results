import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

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
theorem forward_sgd_iter_weak_convergence_from_reversed_5be49c40 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k : ℕ, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k : ℕ, Measure.map (X k) μΩ = dataDist)
    (G : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (γ : ℝ)
    (p : ℝ) (hp : (1 : ℝ) < p)
    (Blim : Ω → Vec d)
    (hBlim_meas : AEMeasurable Blim μΩ)
    (hB_conv : ∀ θ : Vec d,
      Tendsto
        (fun n : ℕ =>
          eLpNorm
            (fun ω : Ω =>
              Blim ω - sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω)
            (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞))),
    ∀ θ0 : Vec d,
      WeakConvergesToMeasure μΩ (fun k => sgdIter G γ X θ0 k) (Measure.map Blim μΩ) := by
  /- @proof-region region.target-node.session.ee3dd1568639c91c begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law G hG_meas γ p hp Blim hBlim_meas hB_conv θ0
  unfold WeakConvergesToMeasure
  intro f
  let R : ℕ → Ω → Vec d := fun n => sgdIter G γ (fun k ω' => X (n - k) ω') θ0 n
  have h_upd_meas : Measurable (fun q : Vec d × 𝒳 => sgdUpdate G γ q.2 q.1) := by
    unfold sgdUpdate
    exact measurable_fst.sub (measurable_const.smul hG_meas)
  have hiter_ae : ∀ (Y : ℕ → Ω → 𝒳), (∀ k : ℕ, AEMeasurable (Y k) μΩ) →
      ∀ m : ℕ, AEMeasurable (sgdIter G γ Y θ0 m) μΩ := by
    intro Y hY m
    induction m with
    | zero => exact aemeasurable_const
    | succ m ih =>
      have hpair : AEMeasurable
          (fun ω : Ω => (sgdIter G γ Y θ0 m ω, Y (m + 1) ω)) μΩ :=
        ih.prodMk (hY (m + 1))
      have hcomp := h_upd_meas.comp_aemeasurable hpair
      simpa [sgdIter, sgdIterFrom] using hcomp
  have hR_ae : ∀ n : ℕ, AEStronglyMeasurable (R n) μΩ := by
    intro n
    have hY : ∀ k : ℕ, AEMeasurable (fun ω : Ω => X (n - k) ω) μΩ :=
      fun k => hX_meas (n - k)
    exact (hiter_ae (fun k ω' => X (n - k) ω') hY n).aestronglyMeasurable
  have h_rev_rev : Tendsto
      (fun n : ℕ => ∫ ω, f (R n ω) ∂μΩ)
      atTop (𝓝 (∫ y, f y ∂Measure.map Blim μΩ)) := by
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    have h_tim : TendstoInMeasure μΩ R atTop Blim := by
      apply MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p)
      · exact hp0
      · exact hR_ae
      · exact hBlim_meas.aestronglyMeasurable
      · simpa [R, eLpNorm_sub_comm] using hB_conv θ0
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    have h_tim_ns : TendstoInMeasure μΩ (R ∘ ns) atTop Blim := h_tim.comp hns
    obtain ⟨ms, _hms_strict, hms_ae⟩ := h_tim_ns.exists_seq_tendsto_ae
    have hF_ae : ∀ᵐ ω ∂μΩ,
        Tendsto (fun i => f (R (ns (ms i)) ω)) atTop (𝓝 (f (Blim ω))) := by
      filter_upwards [hms_ae] with ω hω
      exact (f.continuous.tendsto (Blim ω)).comp hω
    have h_int : Tendsto
        (fun i => ∫ ω, f (R (ns (ms i)) ω) ∂μΩ) atTop
        (𝓝 (∫ ω, f (Blim ω) ∂μΩ)) := by
      apply MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun i ω => f (R (ns (ms i)) ω))
        (f := fun ω => f (Blim ω))
        (bound := fun _ => ‖f‖)
      · intro i
        exact f.continuous.comp_aestronglyMeasurable (hR_ae (ns (ms i)))
      · exact MeasureTheory.integrable_const ‖f‖
      · intro i
        exact Eventually.of_forall fun ω => BoundedContinuousFunction.norm_coe_le_norm f _
      · exact hF_ae
    refine ⟨ms, ?_⟩
    have hmap : (∫ y, f y ∂Measure.map Blim μΩ) = ∫ ω, f (Blim ω) ∂μΩ :=
      MeasureTheory.integral_map hBlim_meas f.continuous.aestronglyMeasurable
    simpa [hmap] using h_int
  have h_forward_rev : ∀ n : ℕ,
      ∫ ω, f (sgdIter G γ X θ0 n ω) ∂μΩ =
        ∫ ω, f (R n ω) ∂μΩ := by
    intro N
    cases N with
    | zero =>
        simp [R, sgdIter, sgdIterFrom]
    | succ n =>
        let comp : (m : ℕ) → (Fin m → 𝒳) → Vec d :=
          fun m => Nat.rec
            (motive := fun m => (Fin m → 𝒳) → Vec d)
            (fun _ => θ0)
            (fun k ih xs =>
              sgdUpdate G γ (xs (Fin.last k))
                (ih (fun i : Fin k => xs (Fin.castSucc i))))
            m
        have hcomp_meas : ∀ m : ℕ, Measurable (comp m) := by
          intro m
          induction m with
          | zero =>
              change Measurable (fun _ : Fin 0 → 𝒳 => θ0)
              exact measurable_const
          | succ k ih =>
              change Measurable (fun xs : Fin (k + 1) → 𝒳 =>
                sgdUpdate G γ (xs (Fin.last k))
                  (comp k (fun i : Fin k => xs (Fin.castSucc i))))
              have hrestr : Measurable
                  (fun xs : Fin (k + 1) → 𝒳 =>
                    fun i : Fin k => xs (Fin.castSucc i)) := by
                apply measurable_pi_lambda
                intro i
                exact measurable_pi_apply _
              have hlast : Measurable
                  (fun xs : Fin (k + 1) → 𝒳 => xs (Fin.last k)) :=
                measurable_pi_apply _
              have hpair : Measurable
                  (fun xs : Fin (k + 1) → 𝒳 =>
                    (comp k (fun i : Fin k => xs (Fin.castSucc i)),
                      xs (Fin.last k))) :=
                (ih.comp hrestr).prodMk hlast
              exact h_upd_meas.comp hpair
        have h_fwd : ∀ (m : ℕ) (ω : Ω),
            sgdIter G γ X θ0 m ω =
              comp m (fun j : Fin m => X (j.1 + 1) ω) := by
          intro m
          induction m with
          | zero =>
              intro ω
              rfl
          | succ k ih =>
              intro ω
              have hsg : sgdIter G γ X θ0 (k + 1) ω =
                  sgdUpdate G γ (X (k + 1) ω)
                    (sgdIter G γ X θ0 k ω) := rfl
              rw [hsg, ih ω]
              change sgdUpdate G γ (X (k + 1) ω)
                  (comp k (fun j : Fin k => X (j.1 + 1) ω)) =
                sgdUpdate G γ (X ((Fin.last k).1 + 1) ω)
                  (comp k (fun i : Fin k => X ((Fin.castSucc i).1 + 1) ω))
              simp only [Fin.val_last, Fin.val_castSucc]
        have h_rev_eval : ∀ m : ℕ, m ≤ n + 1 → ∀ ω : Ω,
            sgdIter G γ (fun k ω' => X (n + 1 - k) ω') θ0 m ω =
              comp m (fun j : Fin m => X (n + 1 - 1 - j.1) ω) := by
          intro m
          induction m with
          | zero =>
              intro _ ω
              rfl
          | succ k ih =>
              intro hk ω
              have hk' : k ≤ n + 1 := Nat.le_of_succ_le hk
              have hsub : n + 1 - (k + 1) = n + 1 - 1 - k := by omega
              have hrec := ih hk' ω
              have hsg : sgdIter G γ (fun k ω' => X (n + 1 - k) ω') θ0 (k + 1) ω =
                  sgdUpdate G γ (X (n + 1 - (k + 1)) ω)
                    (sgdIter G γ (fun k ω' => X (n + 1 - k) ω') θ0 k ω) := rfl
              rw [hsg, hrec, hsub]
              change sgdUpdate G γ (X (n + 1 - 1 - k) ω)
                  (comp k (fun j : Fin k => X (n + 1 - 1 - j.1) ω)) =
                sgdUpdate G γ (X (n + 1 - 1 - (Fin.last k).1) ω)
                  (comp k (fun i : Fin k => X (n + 1 - 1 - (Fin.castSucc i).1) ω))
              simp only [Fin.val_last, Fin.val_castSucc]
        let TF : Ω → (Fin (n + 1) → 𝒳) := fun ω j => X (j.1 + 1) ω
        let TR : Ω → (Fin (n + 1) → 𝒳) := fun ω j => X (n + 1 - 1 - j.1) ω
        have hTF_aemeas : AEMeasurable TF μΩ :=
          aemeasurable_pi_lambda TF (fun j => hX_meas (j.1 + 1))
        have hTR_aemeas : AEMeasurable TR μΩ :=
          aemeasurable_pi_lambda TR (fun j => hX_meas (n + 1 - 1 - j.1))
        have hTF_indep :
            iIndepFun (fun j : Fin (n + 1) => X (j.1 + 1)) μΩ := by
          apply ProbabilityTheory.iIndepFun.precomp
            (f := X) (g := fun j : Fin (n + 1) => j.1 + 1)
          · intro i j hij
            apply Fin.ext
            simp only at hij
            omega
          · exact hX_indep
        have hTR_indep :
            iIndepFun (fun j : Fin (n + 1) => X (n + 1 - 1 - j.1)) μΩ := by
          apply ProbabilityTheory.iIndepFun.precomp
            (f := X) (g := fun j : Fin (n + 1) => n + 1 - 1 - j.1)
          · intro i j hij
            apply Fin.ext
            have hi := i.isLt
            have hj := j.isLt
            simp only at hij
            omega
          · exact hX_indep
        have hTF_map : Measure.map TF μΩ =
            Measure.pi (fun _ : Fin (n + 1) => dataDist) := by
          have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
            (μ := μΩ)
            (f := fun j : Fin (n + 1) => fun ω : Ω => X (j.1 + 1) ω)
            (fun j => hX_meas (j.1 + 1))).mp hTF_indep
          simpa [TF, hX_law] using h
        have hTR_map : Measure.map TR μΩ =
            Measure.pi (fun _ : Fin (n + 1) => dataDist) := by
          have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
            (μ := μΩ)
            (f := fun j : Fin (n + 1) => fun ω : Ω => X (n + 1 - 1 - j.1) ω)
            (fun j => hX_meas (n + 1 - 1 - j.1))).mp hTR_indep
          simpa [TR, hX_law] using h
        have h_law : Measure.map TF μΩ = Measure.map TR μΩ :=
          hTF_map.trans hTR_map.symm
        have hg_meas : Measurable
            (fun xs : Fin (n + 1) → 𝒳 => f (comp (n + 1) xs)) :=
          f.continuous.measurable.comp (hcomp_meas (n + 1))
        have hg_ae_TF : AEStronglyMeasurable
            (fun xs : Fin (n + 1) → 𝒳 => f (comp (n + 1) xs))
            (Measure.map TF μΩ) :=
          hg_meas.aemeasurable.aestronglyMeasurable
        have hg_ae_TR : AEStronglyMeasurable
            (fun xs : Fin (n + 1) → 𝒳 => f (comp (n + 1) xs))
            (Measure.map TR μΩ) :=
          hg_meas.aemeasurable.aestronglyMeasurable
        have hfwd_fun : (fun ω : Ω =>
            f (sgdIter G γ X θ0 (n + 1) ω)) =
            fun ω => f (comp (n + 1) (TF ω)) := by
          funext ω
          simp only [TF]
          rw [h_fwd (n + 1) ω]
        have hrev_fun : (fun ω : Ω => f (R (n + 1) ω)) =
            fun ω => f (comp (n + 1) (TR ω)) := by
          funext ω
          simp only [R, TR]
          exact congrArg f (h_rev_eval (n + 1) le_rfl ω)
        calc
          ∫ ω, f (sgdIter G γ X θ0 (n + 1) ω) ∂μΩ
              = ∫ ω, f (comp (n + 1) (TF ω)) ∂μΩ := by rw [hfwd_fun]
          _ = ∫ xs, f (comp (n + 1) xs) ∂Measure.map TF μΩ :=
                (MeasureTheory.integral_map hTF_aemeas hg_ae_TF).symm
          _ = ∫ xs, f (comp (n + 1) xs) ∂Measure.map TR μΩ := by rw [h_law]
          _ = ∫ ω, f (comp (n + 1) (TR ω)) ∂μΩ :=
                MeasureTheory.integral_map hTR_aemeas hg_ae_TR
          _ = ∫ ω, f (R (n + 1) ω) ∂μΩ := by rw [hrev_fun]
  have h_eq : (fun n : ℕ => ∫ ω, f (sgdIter G γ X θ0 n ω) ∂μΩ) =
      (fun n : ℕ => ∫ ω, f (sgdIter G γ (fun k ω' => X (n - k) ω') θ0 n ω) ∂μΩ) := by
    funext n
    exact h_forward_rev n
  rw [h_eq]
  exact h_rev_rev
  /- @proof-region region.target-node.session.ee3dd1568639c91c end -/

end Statlib.Imported

