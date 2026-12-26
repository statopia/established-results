import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_3_13 {d p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (Θ : Set (ParamSpace p)) (hΘ : IsOpen Θ)
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (φ : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Θ φ)
    (hint1 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d => φ ϑ ℓ x * φ ϑ k x) (P ϑ))
    (hint2 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d =>
        gradInner (hkRep (P ϑ) (φ ϑ ℓ)) (hkRep (P ϑ) (φ ϑ k)) x) (P ϑ))
    (hcont1 : ContinuousOn (fun ϑ => sourceTerm P φ ϑ) Θ)
    (hcont2 : ContinuousOn (fun ϑ => transportTerm P φ ϑ) Θ)
    (T : (Fin n → DataSpace d) → ParamSpace p)
    (hT : IsEstimatorClass n Θ P T)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (hinv : (infoMatrix lam P φ θ).det ≠ 0) :
    LoewnerGE (lam • varMatrix n P θ T + (1 - lam) • senMatrix n P θ T)
        ((1 / (n : ℝ)) • (infoMatrix lam P φ θ)⁻¹) ∧
      (0 < lam → lam < 1 →
        (LoewnerLE (varMatrix n P θ T) ((1 / (n : ℝ)) • Vmat lam P φ θ) →
          LoewnerGE (senMatrix n P θ T) ((1 / (n : ℝ)) • Smat lam P φ θ)) ∧
        (LoewnerLE (senMatrix n P θ T) ((1 / (n : ℝ)) • Smat lam P φ θ) →
          LoewnerGE (varMatrix n P θ T) ((1 / (n : ℝ)) • Vmat lam P φ θ)))
:= by
  /- @proof-region region.root.5aabb83f95af begin -/
  have hfirst : LoewnerGE
      (lam • varMatrix n P θ T + (1 - lam) • senMatrix n P θ T)
      ((1 / (n : ℝ)) • (infoMatrix lam P φ θ)⁻¹) := by
    have hineq : ∀ a b : ParamSpace p,
        (∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2 ≤
          (∑ ℓ : Fin p, ∑ k : Fin p,
            a ℓ * (lam * varMatrix n P θ T ℓ k +
              (1 - lam) * senMatrix n P θ T ℓ k) * a k) *
          ((n : ℝ) * (∑ ℓ : Fin p, ∑ k : Fin p,
            b ℓ * infoMatrix lam P φ θ ℓ k * b k)) := by
      intro a b
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hΘ.mem_nhds hθ)
      let δ : ℝ := ε / (2 * (‖b‖ + 1))
      have hδ : 0 < δ := by
        apply div_pos hε
        positivity
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ + s • (δ • b) ∈ Θ := by
        intro s hs
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hsabs : |s| ≤ 1 := by
          rw [abs_of_nonneg hs.1]
          exact hs.2
        calc
          ‖s • (δ • b)‖ = |s| * ‖δ • b‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          _ = |s| * (δ * ‖b‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
          _ ≤ 1 * (δ * ‖b‖) := by
            gcongr
          _ ≤ 1 * (δ * (‖b‖ + 1)) := by
            gcongr
            linarith [norm_nonneg b]
          _ = δ * (‖b‖ + 1) := by ring
          _ = ε / 2 := by
            dsimp [δ]
            have hb1 : ‖b‖ + 1 ≠ 0 := by positivity
            field_simp [hb1]
          _ < ε := by linarith
      have hae := weighted_cs_segment_inequality_e21c564b
        d p n hp hn Θ hΘ P hP lam hlam0 hlam1 φ hHK hint1 hint2 T hT θ hθ a b δ hδ hseg
      let QVS : ℝ → ℝ := fun s =>
        ∑ ℓ : Fin p, ∑ k : Fin p,
          a ℓ * (lam * varMatrix n P (θ + s • (δ • b)) T ℓ k +
            (1 - lam) * senMatrix n P (θ + s • (δ • b)) T ℓ k) * a k
      let QI : ℝ → ℝ := fun s =>
        ∑ ℓ : Fin p, ∑ k : Fin p,
          b ℓ * infoMatrix lam P φ (θ + s • (δ • b)) ℓ k * b k
      have hae' : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          (∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2 ≤ QVS s * ((n : ℝ) * QI s) := by
        simpa [QVS, QI, Finset.mul_sum, mul_assoc] using hae
      have hpath : ContinuousAt (fun s : ℝ => θ + s • (δ • b)) 0 := by
        exact continuousAt_const.add
          ((continuous_id.smul continuous_const).continuousAt)
      rcases hT with ⟨_, _, _, _, _, hvar_cont, hsen_cont⟩
      have hvar_at : ContinuousAt (fun ϑ : ParamSpace p => varMatrix n P ϑ T) θ :=
        hvar_cont.continuousAt (hΘ.mem_nhds hθ)
      have hsen_at : ContinuousAt (fun ϑ : ParamSpace p => senMatrix n P ϑ T) θ :=
        hsen_cont.continuousAt (hΘ.mem_nhds hθ)
      have hsrc_at : ContinuousAt (fun ϑ : ParamSpace p => sourceTerm P φ ϑ) θ :=
        hcont1.continuousAt (hΘ.mem_nhds hθ)
      have htr_at : ContinuousAt (fun ϑ : ParamSpace p => transportTerm P φ ϑ) θ :=
        hcont2.continuousAt (hΘ.mem_nhds hθ)
      let θ₀ : ParamSpace p := θ + (0 : ℝ) • (δ • b)
      have hθ₀ : θ₀ = θ := by
        dsimp [θ₀]
        simp
      have hpath' : ContinuousAt (fun s : ℝ => θ + s • (δ • b)) 0 := hpath
      have hvar_at0 : ContinuousAt (fun ϑ : ParamSpace p => varMatrix n P ϑ T) θ₀ := by
        rw [hθ₀]
        exact hvar_at
      have hsen_at0 : ContinuousAt (fun ϑ : ParamSpace p => senMatrix n P ϑ T) θ₀ := by
        rw [hθ₀]
        exact hsen_at
      have hsrc_at0 : ContinuousAt (fun ϑ : ParamSpace p => sourceTerm P φ ϑ) θ₀ := by
        rw [hθ₀]
        exact hsrc_at
      have htr_at0 : ContinuousAt (fun ϑ : ParamSpace p => transportTerm P φ ϑ) θ₀ := by
        rw [hθ₀]
        exact htr_at
      have hvar_s : ContinuousAt
          (fun s : ℝ => varMatrix n P (θ + s • (δ • b)) T) 0 := by
        simpa [Function.comp] using hvar_at0.comp hpath
      have hsen_s : ContinuousAt
          (fun s : ℝ => senMatrix n P (θ + s • (δ • b)) T) 0 := by
        simpa [Function.comp] using hsen_at0.comp hpath
      have hsrc_s : ContinuousAt
          (fun s : ℝ => sourceTerm P φ (θ + s • (δ • b))) 0 := by
        simpa [Function.comp] using hsrc_at0.comp hpath
      have htr_s : ContinuousAt
          (fun s : ℝ => transportTerm P φ (θ + s • (δ • b))) 0 := by
        simpa [Function.comp] using htr_at0.comp hpath
      have hinfo_s : ContinuousAt
          (fun s : ℝ => infoMatrix lam P φ (θ + s • (δ • b))) 0 := by
        dsimp [infoMatrix]
        exact (continuousAt_const.smul hsrc_s).add
          (continuousAt_const.smul htr_s)
      have entry_cont : ∀ (ℓ k : Fin p),
          ContinuousAt (fun s : ℝ => varMatrix n P (θ + s • (δ • b)) T ℓ k) 0 ∧
          ContinuousAt (fun s : ℝ => senMatrix n P (θ + s • (δ • b)) T ℓ k) 0 ∧
          ContinuousAt (fun s : ℝ => infoMatrix lam P φ (θ + s • (δ • b)) ℓ k) 0 := by
        intro ℓ k
        constructor
        · have hrow : ContinuousAt
              (fun s : ℝ => (varMatrix n P (θ + s • (δ • b)) T) ℓ) 0 := by
            simpa [Function.comp] using (continuous_apply ℓ).continuousAt.comp hvar_s
          simpa [Function.comp] using (continuous_apply k).continuousAt.comp hrow
        constructor
        · have hrow : ContinuousAt
              (fun s : ℝ => (senMatrix n P (θ + s • (δ • b)) T) ℓ) 0 := by
            simpa [Function.comp] using (continuous_apply ℓ).continuousAt.comp hsen_s
          simpa [Function.comp] using (continuous_apply k).continuousAt.comp hrow
        · have hrow : ContinuousAt
              (fun s : ℝ => (infoMatrix lam P φ (θ + s • (δ • b))) ℓ) 0 := by
            simpa [Function.comp] using (continuous_apply ℓ).continuousAt.comp hinfo_s
          simpa [Function.comp] using (continuous_apply k).continuousAt.comp hrow
      have sum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
          (∀ i ∈ s, ContinuousAt (f i) 0) →
          ContinuousAt (fun x : ℝ => ∑ i ∈ s, f i x) 0 := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty =>
            simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
        | insert i s hi ih =>
            have hfi : ContinuousAt (f i) 0 := hf i (Finset.mem_insert_self i s)
            have hfs : ∀ j ∈ s, ContinuousAt (f j) 0 := by
              intro j hj
              exact hf j (Finset.mem_insert_of_mem hj)
            have hsum := ih hfs
            have hadd : ContinuousAt (fun x : ℝ => f i x + ∑ j ∈ s, f j x) 0 :=
              hfi.add hsum
            simpa [Finset.sum_insert hi] using hadd
      have hQVS : ContinuousAt QVS 0 := by
        dsimp [QVS]
        refine sum_cont Finset.univ _ ?_
        intro ℓ hℓ
        refine sum_cont Finset.univ _ ?_
        intro k hk
        obtain ⟨hvar_e, hsen_e, -⟩ := entry_cont ℓ k
        have hcomb : ContinuousAt (fun s : ℝ =>
            lam * varMatrix n P (θ + s • (δ • b)) T ℓ k +
              (1 - lam) * senMatrix n P (θ + s • (δ • b)) T ℓ k) 0 :=
          (continuousAt_const.mul hvar_e).add (continuousAt_const.mul hsen_e)
        exact ((continuousAt_const.mul hcomb).mul continuousAt_const)
      have hQI : ContinuousAt QI 0 := by
        dsimp [QI]
        refine sum_cont Finset.univ _ ?_
        intro ℓ hℓ
        refine sum_cont Finset.univ _ ?_
        intro k hk
        obtain ⟨-, -, hinfo_e⟩ := entry_cont ℓ k
        exact ((continuousAt_const.mul hinfo_e).mul continuousAt_const)
      let G : ℝ → ℝ := fun s => QVS s * ((n : ℝ) * QI s) -
        (∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2
      have hGcont : ContinuousAt G 0 := by
        dsimp [G]
        exact (hQVS.mul (continuousAt_const.mul hQI)).sub continuousAt_const
      by_contra hle
      have hle' : QVS 0 * ((n : ℝ) * QI 0) < (∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2 := by
        have h := not_le.mp hle
        simpa [QVS, QI] using h
      have hG0 : G 0 < 0 := by
        dsimp [G]
        linarith
      have hevneg : ∀ᶠ s in nhds (0 : ℝ), G s < 0 :=
        hGcont.eventually_lt continuousAt_const hG0
      obtain ⟨r, hr, hballG⟩ := Metric.mem_nhds_iff.mp hevneg
      let t : ℝ := min 1 (r / 2)
      have htpos : 0 < t := by
        dsimp [t]
        exact lt_min zero_lt_one (half_pos hr)
      have htle1 : t ≤ 1 := min_le_left _ _
      have htler : t < r := by
        have := min_le_right (1 : ℝ) (r / 2)
        linarith
      have hsub : Set.Ioo (0 : ℝ) t ⊆
          {s : ℝ | ¬ ((∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2 ≤ QVS s * ((n : ℝ) * QI s))} := by
        intro s hs
        have hs0 : 0 < s := hs.1
        have hsr : s < r := lt_of_lt_of_le hs.2 (le_of_lt htler)
        have hsball : s ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
          exact hsr
        have hneg := hballG hsball
        dsimp [G] at hneg
        apply not_le.mpr
        linarith
      have hbadzero : (volume.restrict (Set.Ioo (0 : ℝ) 1))
          {s : ℝ | ¬ ((∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2 ≤ QVS s * ((n : ℝ) * QI s))} = 0 :=
        MeasureTheory.ae_iff.mp hae'
      have hinterzero : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) t) = 0 :=
        measure_mono_null hsub hbadzero
      have hsubset1 : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        exact ⟨hx.1, lt_of_lt_of_le hx.2 htle1⟩
      have hposinterval : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) t) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsubset1,
          Real.volume_Ioo]
        simp only [sub_zero]
        exact (ENNReal.ofReal_pos.mpr htpos).ne'
      exact hposinterval hinterzero
    have hsrc_herm : (sourceTerm P φ θ).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [sourceTerm]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have htr_herm : (transportTerm P φ θ).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [transportTerm]
      apply integral_congr_ae
      filter_upwards with x
      simp [gradInner, mul_comm]
    have hvar_herm : (varMatrix n P θ T).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [varMatrix]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hsen_herm : (senMatrix n P θ T).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [senMatrix]
      apply integral_congr_ae
      filter_upwards with x
      simp [mul_comm]
    have hsrc_psd : (sourceTerm P φ θ).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsrc_herm
      intro x
      have hterm_int : ∀ (ℓ k : Fin p),
          Integrable (fun y : DataSpace d =>
            x ℓ * (φ θ ℓ y * φ θ k y) * x k) (P θ) := by
        intro ℓ k
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (hint1 θ hθ ℓ k).const_mul (x ℓ * x k)
      have hterm_eq : ∀ (ℓ k : Fin p),
          (∫ y : DataSpace d, x ℓ * (φ θ ℓ y * φ θ k y) * x k ∂(P θ)) =
            x ℓ * (∫ y : DataSpace d, φ θ ℓ y * φ θ k y ∂(P θ)) * x k := by
        intro ℓ k
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      have hinner_int : ∀ ℓ : Fin p,
          Integrable (fun y : DataSpace d =>
            ∑ k : Fin p, x ℓ * (φ θ ℓ y * φ θ k y) * x k) (P θ) := by
        intro ℓ
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun k _ => hterm_int ℓ k)
      have hsum_int : Integrable (fun y : DataSpace d =>
          ∑ ℓ : Fin p, ∑ k : Fin p,
            x ℓ * (φ θ ℓ y * φ θ k y) * x k) (P θ) := by
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun ℓ _ => hinner_int ℓ)
      have hintegral_sum :
          (∫ y : DataSpace d,
            (∑ ℓ : Fin p, ∑ k : Fin p,
              x ℓ * (φ θ ℓ y * φ θ k y) * x k) ∂(P θ)) =
          ∑ ℓ : Fin p, ∑ k : Fin p,
            ∫ y : DataSpace d, x ℓ * (φ θ ℓ y * φ θ k y) * x k ∂(P θ) := by
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun ℓ _ => hinner_int ℓ)]
        refine Finset.sum_congr rfl ?_
        intro ℓ hℓ
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun k _ => hterm_int ℓ k)]
      have hsquare : ∀ y : DataSpace d,
          (∑ ℓ : Fin p, ∑ k : Fin p,
            x ℓ * (φ θ ℓ y * φ θ k y) * x k) =
          (∑ ℓ : Fin p, x ℓ * φ θ ℓ y) ^ 2 := by
        intro y
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro ℓ hℓ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        ring
      have hdot :
          star x ⬝ᵥ (sourceTerm P φ θ).mulVec x =
            ∑ ℓ : Fin p, ∑ k : Fin p,
              x ℓ * (∫ y : DataSpace d, φ θ ℓ y * φ θ k y ∂(P θ)) * x k := by
        simp [dotProduct, Matrix.mulVec, sourceTerm, Finset.mul_sum, mul_assoc]
      have hquad :
          star x ⬝ᵥ (sourceTerm P φ θ).mulVec x =
            ∫ y : DataSpace d,
              (∑ ℓ : Fin p, x ℓ * φ θ ℓ y) ^ 2 ∂(P θ) := by
        calc
          star x ⬝ᵥ (sourceTerm P φ θ).mulVec x =
              ∑ ℓ : Fin p, ∑ k : Fin p,
                x ℓ * (∫ y : DataSpace d, φ θ ℓ y * φ θ k y ∂(P θ)) * x k := hdot
          _ = ∑ ℓ : Fin p, ∑ k : Fin p,
                ∫ y : DataSpace d,
                  x ℓ * (φ θ ℓ y * φ θ k y) * x k ∂(P θ) := by
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact (hterm_eq ℓ k).symm
          _ = ∫ y : DataSpace d,
                (∑ ℓ : Fin p, ∑ k : Fin p,
                  x ℓ * (φ θ ℓ y * φ θ k y) * x k) ∂(P θ) := hintegral_sum.symm
          _ = ∫ y : DataSpace d,
                (∑ ℓ : Fin p, x ℓ * φ θ ℓ y) ^ 2 ∂(P θ) := by
            apply integral_congr_ae
            filter_upwards with y
            exact hsquare y
      rw [hquad]
      exact integral_nonneg (fun y => sq_nonneg (∑ ℓ : Fin p, x ℓ * φ θ ℓ y))
    let rep : Fin p → DataSpace d → ℝ := fun ℓ => hkRep (P θ) (φ θ ℓ)
    have htr_psd : (transportTerm P φ θ).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg htr_herm
      intro x
      have hterm_int : ∀ (ℓ k : Fin p),
          Integrable (fun y : DataSpace d =>
            x ℓ * gradInner (rep ℓ) (rep k) y * x k) (P θ) := by
        intro ℓ k
        simpa [rep, mul_assoc, mul_left_comm, mul_comm] using
          (hint2 θ hθ ℓ k).const_mul (x ℓ * x k)
      have hterm_eq : ∀ (ℓ k : Fin p),
          (∫ y : DataSpace d,
            x ℓ * gradInner (rep ℓ) (rep k) y * x k ∂(P θ)) =
            x ℓ * (∫ y : DataSpace d, gradInner (rep ℓ) (rep k) y ∂(P θ)) * x k := by
        intro ℓ k
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      have hinner_int : ∀ ℓ : Fin p,
          Integrable (fun y : DataSpace d =>
            ∑ k : Fin p, x ℓ * gradInner (rep ℓ) (rep k) y * x k) (P θ) := by
        intro ℓ
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun k _ => hterm_int ℓ k)
      have hintegral_sum :
          (∫ y : DataSpace d,
            (∑ ℓ : Fin p, ∑ k : Fin p,
              x ℓ * gradInner (rep ℓ) (rep k) y * x k) ∂(P θ)) =
          ∑ ℓ : Fin p, ∑ k : Fin p,
            ∫ y : DataSpace d,
              x ℓ * gradInner (rep ℓ) (rep k) y * x k ∂(P θ) := by
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun ℓ _ => hinner_int ℓ)]
        refine Finset.sum_congr rfl ?_
        intro ℓ hℓ
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun k _ => hterm_int ℓ k)]
      have hpoint : ∀ y : DataSpace d,
          (∑ ℓ : Fin p, ∑ k : Fin p,
            x ℓ * gradInner (rep ℓ) (rep k) y * x k) =
          ∑ a : Fin d, (∑ ℓ : Fin p, x ℓ * pderiv (rep ℓ) y a) ^ 2 := by
        intro y
        calc
          (∑ ℓ : Fin p, ∑ k : Fin p,
            x ℓ * gradInner (rep ℓ) (rep k) y * x k) =
              ∑ ℓ : Fin p, ∑ k : Fin p, ∑ a : Fin d,
                x ℓ * (pderiv (rep ℓ) y a * pderiv (rep k) y a) * x k := by
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            refine Finset.sum_congr rfl ?_
            intro k hk
            dsimp [gradInner]
            rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ ℓ : Fin p, ∑ a : Fin d, ∑ k : Fin p,
                x ℓ * (pderiv (rep ℓ) y a * pderiv (rep k) y a) * x k := by
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            rw [Finset.sum_comm]
          _ = ∑ a : Fin d, ∑ ℓ : Fin p, ∑ k : Fin p,
                x ℓ * (pderiv (rep ℓ) y a * pderiv (rep k) y a) * x k := by
            rw [Finset.sum_comm]
          _ = ∑ a : Fin d,
                (∑ ℓ : Fin p, x ℓ * pderiv (rep ℓ) y a) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
      have hdot :
          star x ⬝ᵥ (transportTerm P φ θ).mulVec x =
            ∑ ℓ : Fin p, ∑ k : Fin p,
              x ℓ * (∫ y : DataSpace d, gradInner (rep ℓ) (rep k) y ∂(P θ)) * x k := by
        simp [dotProduct, Matrix.mulVec, transportTerm, rep, Finset.mul_sum, mul_assoc]
      have hquad :
          star x ⬝ᵥ (transportTerm P φ θ).mulVec x =
            ∫ y : DataSpace d,
              (∑ ℓ : Fin p, ∑ k : Fin p,
                x ℓ * gradInner (rep ℓ) (rep k) y * x k) ∂(P θ) := by
        calc
          star x ⬝ᵥ (transportTerm P φ θ).mulVec x =
              ∑ ℓ : Fin p, ∑ k : Fin p,
                x ℓ * (∫ y : DataSpace d, gradInner (rep ℓ) (rep k) y ∂(P θ)) * x k := hdot
          _ = ∑ ℓ : Fin p, ∑ k : Fin p,
                ∫ y : DataSpace d,
                  x ℓ * gradInner (rep ℓ) (rep k) y * x k ∂(P θ) := by
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact (hterm_eq ℓ k).symm
          _ = ∫ y : DataSpace d,
                (∑ ℓ : Fin p, ∑ k : Fin p,
                  x ℓ * gradInner (rep ℓ) (rep k) y * x k) ∂(P θ) :=
            hintegral_sum.symm
      rw [hquad]
      exact integral_nonneg (fun y => by
        rw [hpoint y]
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _))
    let I : Matrix (Fin p) (Fin p) ℝ := infoMatrix lam P φ θ
    have hI_psd : I.PosSemidef := by
      dsimp [I, infoMatrix]
      exact (hsrc_psd.smul hlam0).add (htr_psd.smul (sub_nonneg.mpr hlam1))
    have hIinv_psd : I⁻¹.PosSemidef := hI_psd.inv
    have hIinv_herm : I⁻¹.IsHermitian :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hIinv_psd).1
    have hdet_unit : IsUnit I.det :=
      isUnit_iff_ne_zero.mpr (by simpa [I] using hinv)
    have hI_mul_inv : I * I⁻¹ = 1 := Matrix.mul_nonsing_inv I hdet_unit
    have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hdet_unit
    have hq_pos : ∀ x : ParamSpace p, x ≠ 0 →
        0 < ∑ ℓ : Fin p, ∑ k : Fin p, x ℓ * I⁻¹ ℓ k * x k := by
      intro x hxne
      let b : ParamSpace p := I⁻¹.mulVec x
      have hIb : I.mulVec b = x := by
        dsimp [b]
        rw [Matrix.mulVec_mulVec, hI_mul_inv, Matrix.one_mulVec]
      have hq_b : (∑ ℓ : Fin p, ∑ k : Fin p, x ℓ * I⁻¹ ℓ k * x k) =
          ∑ ℓ : Fin p, b ℓ * x ℓ := by
        dsimp [b, Matrix.mulVec]
        refine Finset.sum_congr rfl ?_
        intro ℓ hℓ
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k hk
        ring
      have hq_nonneg : 0 ≤ ∑ ℓ : Fin p, ∑ k : Fin p, x ℓ * I⁻¹ ℓ k * x k := by
        rw [hq_b]
        have hdot : 0 ≤ ∑ ℓ : Fin p, b ℓ * (I.mulVec b) ℓ := by
          simpa [dotProduct] using hI_psd.dotProduct_mulVec_nonneg b
        rw [hIb] at hdot
        exact hdot
      have hq_ne : (∑ ℓ : Fin p, ∑ k : Fin p, x ℓ * I⁻¹ ℓ k * x k) ≠ 0 := by
        intro hq0
        have hsum0 : ∑ ℓ : Fin p, b ℓ * x ℓ = 0 := by
          rw [← hq_b]
          exact hq0
        have hdot0 : star b ⬝ᵥ I.mulVec b = 0 := by
          simpa [dotProduct, hIb] using hsum0
        have hIb0 : I.mulVec b = 0 :=
          (hI_psd.dotProduct_mulVec_zero_iff b).mp hdot0
        apply hxne
        calc
          x = I.mulVec b := hIb.symm
          _ = 0 := hIb0
      exact lt_of_le_of_ne hq_nonneg (Ne.symm hq_ne)
    let M : Matrix (Fin p) (Fin p) ℝ :=
      lam • varMatrix n P θ T + (1 - lam) • senMatrix n P θ T
    have hM_entries : ∀ (ℓ k : Fin p), M ℓ k = M k ℓ := by
      intro ℓ k
      have hv : varMatrix n P θ T ℓ k = varMatrix n P θ T k ℓ := by
        simpa using (Matrix.IsHermitian.ext_iff.mp hvar_herm) k ℓ
      have hs : senMatrix n P θ T ℓ k = senMatrix n P θ T k ℓ := by
        simpa using (Matrix.IsHermitian.ext_iff.mp hsen_herm) k ℓ
      dsimp [M]
      change lam * varMatrix n P θ T ℓ k +
          (1 - lam) * senMatrix n P θ T ℓ k =
        lam * varMatrix n P θ T k ℓ +
          (1 - lam) * senMatrix n P θ T k ℓ
      rw [hv, hs]
    have hM_herm : M.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simpa using hM_entries k ℓ
    have hIinv_symm : ∀ (ℓ k : Fin p), (I⁻¹) ℓ k = (I⁻¹) k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hIinv_herm) k ℓ
    let c : ℝ := 1 / (n : ℝ)
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      positivity
    have hDiff_herm : (M - c • I⁻¹).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp only [smul_eq_mul]
      rw [hM_entries k ℓ, hIinv_symm k ℓ]
    have hquad_nonneg : ∀ x : ParamSpace p,
        0 ≤ star x ⬝ᵥ (M - c • I⁻¹).mulVec x := by
      intro x
      let b : ParamSpace p := I⁻¹.mulVec x
      let q : ℝ := ∑ ℓ : Fin p, ∑ k : Fin p, x ℓ * I⁻¹ ℓ k * x k
      have hIb : I.mulVec b = x := by
        dsimp [b]
        rw [Matrix.mulVec_mulVec, hI_mul_inv, Matrix.one_mulVec]
      have hq_b : q = ∑ ℓ : Fin p, b ℓ * x ℓ := by
        dsimp [q, b, Matrix.mulVec]
        refine Finset.sum_congr rfl ?_
        intro ℓ hℓ
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k hk
        ring
      by_cases hx0 : x = 0
      · rw [hx0]
        simp [Matrix.mulVec]
      · let QMx : ℝ := ∑ ℓ : Fin p, ∑ k : Fin p,
            x ℓ * (lam * varMatrix n P θ T ℓ k +
              (1 - lam) * senMatrix n P θ T ℓ k) * x k
        have hqpos : 0 < q := hq_pos x hx0
        have hxb : (∑ ℓ : Fin p, x ℓ * b ℓ) = q := by
          rw [hq_b]
          refine Finset.sum_congr rfl ?_
          intro ℓ hℓ
          ring
        have hQI_b : (∑ ℓ : Fin p, ∑ k : Fin p,
            b ℓ * I ℓ k * b k) = q := by
          have h1 : (∑ ℓ : Fin p, ∑ k : Fin p,
              b ℓ * I ℓ k * b k) = ∑ ℓ : Fin p, b ℓ * (I.mulVec b) ℓ := by
            dsimp [Matrix.mulVec]
            refine Finset.sum_congr rfl ?_
            intro ℓ hℓ
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
          calc
            (∑ ℓ : Fin p, ∑ k : Fin p, b ℓ * I ℓ k * b k) =
                ∑ ℓ : Fin p, b ℓ * (I.mulVec b) ℓ := h1
            _ = ∑ ℓ : Fin p, b ℓ * x ℓ := by rw [hIb]
            _ = q := hq_b.symm
        have hi := hineq x b
        rw [hxb, hQI_b] at hi
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hqsq : q * q ≤ (QMx * (n : ℝ)) * q := by
          nlinarith [hi]
        have hqle : q ≤ QMx * (n : ℝ) :=
          (mul_le_mul_iff_of_pos_right hqpos).mp hqsq
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        have hleft : (c * q) * (n : ℝ) = q := by
          dsimp [c]
          field_simp [hnne]
        have hc_q_le : c * q ≤ QMx := by
          have htmp : (c * q) * (n : ℝ) ≤ QMx * (n : ℝ) := by
            rw [hleft]
            exact hqle
          exact (mul_le_mul_iff_of_pos_right hnpos).mp htmp
        have hdot_eq :
            star x ⬝ᵥ (M - c • I⁻¹).mulVec x = QMx - c * q := by
          dsimp [QMx, q, M, I, c]
          simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
            Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, sub_mul,
            mul_assoc, mul_left_comm, mul_comm]
        rw [hdot_eq]
        linarith
    have hMdiff_psd : (M - c • I⁻¹).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDiff_herm hquad_nonneg
    dsimp [LoewnerGE]
    simpa [M, I, c] using hMdiff_psd
  
  constructor
  · exact hfirst
  · intro hlam_pos hlam_lt
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let c : ℝ := 1 / (n : ℝ)
    have hcpos : 0 < c := by
      dsimp [c]
      positivity
    let V : Matrix (Fin p) (Fin p) ℝ := varMatrix n P θ T
    let S : Matrix (Fin p) (Fin p) ℝ := senMatrix n P θ T
    let S0 : Matrix (Fin p) (Fin p) ℝ := sourceTerm P φ θ
    let T0 : Matrix (Fin p) (Fin p) ℝ := transportTerm P φ θ
    let I : Matrix (Fin p) (Fin p) ℝ := infoMatrix lam P φ θ
    let Vt : Matrix (Fin p) (Fin p) ℝ := Vmat lam P φ θ
    let St : Matrix (Fin p) (Fin p) ℝ := Smat lam P φ θ
    have hS0_herm : S0.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [S0, sourceTerm]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hT0_herm : T0.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [T0, transportTerm]
      apply integral_congr_ae
      filter_upwards with x
      simp [gradInner, mul_comm]
    have hV_herm : V.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [V, varMatrix]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hS_herm : S.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      dsimp [S, senMatrix]
      apply integral_congr_ae
      filter_upwards with x
      simp [mul_comm]
    have hS0_symm : ∀ (ℓ k : Fin p), S0 ℓ k = S0 k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hS0_herm) k ℓ
    have hT0_symm : ∀ (ℓ k : Fin p), T0 ℓ k = T0 k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hT0_herm) k ℓ
    have hS0_trans : S0.transpose = S0 := by
      apply Matrix.ext
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hS0_herm) ℓ k
    have hT0_trans : T0.transpose = T0 := by
      apply Matrix.ext
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hT0_herm) ℓ k
    have hI_trans : I.transpose = I := by
      apply Matrix.ext
      intro ℓ k
      dsimp [I, infoMatrix]
      change lam * S0 k ℓ + (1 - lam) * T0 k ℓ =
        lam * S0 ℓ k + (1 - lam) * T0 ℓ k
      rw [hS0_symm k ℓ, hT0_symm k ℓ]
    have hIinv_trans : (I⁻¹).transpose = I⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hI_trans]
    have hdet_unit : IsUnit I.det :=
      isUnit_iff_ne_zero.mpr (by simpa [I] using hinv)
    have hI_mul_inv : I * I⁻¹ = 1 := Matrix.mul_nonsing_inv I hdet_unit
    have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hdet_unit
    have hVt_trans : Vt.transpose = Vt := by
      dsimp [Vt, Vmat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hIinv_trans, hS0_trans]
      rw [Matrix.mul_assoc]
    have hSt_trans : St.transpose = St := by
      dsimp [St, Smat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hIinv_trans, hT0_trans]
      rw [Matrix.mul_assoc]
    have hVt_herm : Vt.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A ℓ k) hVt_trans
      simpa using h
    have hSt_herm : St.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A ℓ k) hSt_trans
      simpa using h
    have hcombine : lam • Vt + (1 - lam) • St = I⁻¹ := by
      calc
        lam • Vt + (1 - lam) • St =
            lam • (I⁻¹ * S0 * I⁻¹) + (1 - lam) • (I⁻¹ * T0 * I⁻¹) := rfl
        _ = I⁻¹ * (lam • S0 + (1 - lam) • T0) * I⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_assoc]
        _ = I⁻¹ * I * I⁻¹ := by
          have hSI : lam • S0 + (1 - lam) • T0 = I := rfl
          rw [hSI]
        _ = I⁻¹ := by
          rw [hI_inv_mul, Matrix.one_mul]
    have hV_symm : ∀ (ℓ k : Fin p), V ℓ k = V k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hV_herm) k ℓ
    have hS_symm : ∀ (ℓ k : Fin p), S ℓ k = S k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hS_herm) k ℓ
    have hVt_symm : ∀ (ℓ k : Fin p), Vt ℓ k = Vt k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hVt_herm) k ℓ
    have hSt_symm : ∀ (ℓ k : Fin p), St ℓ k = St k ℓ := by
      intro ℓ k
      simpa using (Matrix.IsHermitian.ext_iff.mp hSt_herm) k ℓ
    have hSdiff_herm : (S - c • St).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      rw [Matrix.sub_apply, Matrix.sub_apply]
      change S k ℓ - c * St k ℓ = S ℓ k - c * St ℓ k
      rw [hS_symm k ℓ, hSt_symm k ℓ]
    have hVdiff_herm : (V - c • Vt).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ℓ k
      simp only [star_trivial]
      rw [Matrix.sub_apply, Matrix.sub_apply]
      change V k ℓ - c * Vt k ℓ = V ℓ k - c * Vt ℓ k
      rw [hV_symm k ℓ, hVt_symm k ℓ]
    let quad : Matrix (Fin p) (Fin p) ℝ → ParamSpace p → ℝ :=
      fun A u => ∑ ℓ : Fin p, ∑ k : Fin p, u ℓ * A ℓ k * u k
    have dot_quad : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (u : ParamSpace p),
        star u ⬝ᵥ A.mulVec u = quad A u := by
      intro A u
      dsimp [quad]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have quad_add : ∀ (A B : Matrix (Fin p) (Fin p) ℝ) (u : ParamSpace p),
        quad (A + B) u = quad A u + quad B u := by
      intro A B u
      dsimp [quad]
      simp [Finset.sum_add_distrib, mul_add, add_mul]
    have quad_sub : ∀ (A B : Matrix (Fin p) (Fin p) ℝ) (u : ParamSpace p),
        quad (A - B) u = quad A u - quad B u := by
      intro A B u
      dsimp [quad]
      simp [Finset.sum_sub_distrib, mul_sub, sub_mul]
    have quad_smul : ∀ (a : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (u : ParamSpace p),
        quad (a • A) u = a * quad A u := by
      intro a A u
      dsimp [quad]
      simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    have hP : ((lam • V + (1 - lam) • S) - c • I⁻¹).PosSemidef := by
      dsimp [LoewnerGE] at hfirst
      simpa [V, S, I, c] using hfirst
    have hkey : ∀ u : ParamSpace p,
        0 ≤ lam * (quad V u - c * quad Vt u) +
          (1 - lam) * (quad S u - c * quad St u) := by
      intro u
      have hp_u : 0 ≤ quad ((lam • V + (1 - lam) • S) - c • I⁻¹) u := by
        have h := hP.dotProduct_mulVec_nonneg u
        rw [← dot_quad _ u]
        simpa using h
      have hqI : quad (I⁻¹) u = lam * quad Vt u + (1 - lam) * quad St u := by
        rw [← hcombine]
        simp only [quad_add, quad_smul]
      have hp_expr : 0 ≤ lam * quad V u + (1 - lam) * quad S u -
          c * (lam * quad Vt u + (1 - lam) * quad St u) := by
        have htmp := hp_u
        simp only [quad_sub, quad_add, quad_smul] at htmp
        rwa [hqI] at htmp
      have hrewrite :
          lam * quad V u + (1 - lam) * quad S u -
              c * (lam * quad Vt u + (1 - lam) * quad St u) =
            lam * (quad V u - c * quad Vt u) +
              (1 - lam) * (quad S u - c * quad St u) := by
        ring
      rwa [hrewrite] at hp_expr
    constructor
    · intro hLEv
      dsimp [LoewnerLE] at hLEv
      have hSfinal_psd : (S - c • St).PosSemidef := by
        apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSdiff_herm
        intro u
        have hvdot := hLEv.dotProduct_mulVec_nonneg u
        have hvquad : 0 ≤ quad (c • Vt - V) u := by
          rw [← dot_quad _ u]
          simpa [V, Vt, c] using hvdot
        have hA : quad V u - c * quad Vt u ≤ 0 := by
          have htmp := hvquad
          simp only [quad_sub, quad_smul] at htmp
          linarith
        have hkeyu := hkey u
        have hB_nonneg : 0 ≤ (1 - lam) * (quad S u - c * quad St u) := by
          have hlamA : lam * (quad V u - c * quad Vt u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlam0 hA
          linarith [hkeyu, hlamA]
        have hB : 0 ≤ quad S u - c * quad St u :=
          nonneg_of_mul_nonneg_right hB_nonneg (by linarith)
        rw [dot_quad]
        simpa [quad_sub, quad_smul] using hB
      simpa [LoewnerGE, S, St, c] using hSfinal_psd
    · intro hLEs
      dsimp [LoewnerLE] at hLEs
      have hVfinal_psd : (V - c • Vt).PosSemidef := by
        apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hVdiff_herm
        intro u
        have hsdot := hLEs.dotProduct_mulVec_nonneg u
        have hsquad : 0 ≤ quad (c • St - S) u := by
          rw [← dot_quad _ u]
          simpa [S, St, c] using hsdot
        have hA : quad S u - c * quad St u ≤ 0 := by
          have htmp := hsquad
          simp only [quad_sub, quad_smul] at htmp
          linarith
        have hkeyu := hkey u
        have hB_nonneg : 0 ≤ lam * (quad V u - c * quad Vt u) := by
          have hrem : (1 - lam) * (quad S u - c * quad St u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlam1) hA
          linarith [hkeyu, hrem]
        have hB : 0 ≤ quad V u - c * quad Vt u :=
          nonneg_of_mul_nonneg_right hB_nonneg hlam_pos
        rw [dot_quad]
        simpa [quad_sub, quad_smul] using hB
      simpa [LoewnerGE, V, Vt, c] using hVfinal_psd
  /- @proof-region region.root.5aabb83f95af end -/

-- Paper root revision 1d5a3db6-a984-4bd0-83ee-1eb8a6d1f665

