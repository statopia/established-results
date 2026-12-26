import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem wishart_trace_tendsto_in_measure_4044a28f : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N P : ℕ → ℕ)
    (hNpos : ∀ k : ℕ, 0 < N k) (hPpos : ∀ k : ℕ, 0 < P k)
    (hNinf : Tendsto N atTop atTop)
    (c : ℝ) (hc : 0 < c)
    (hRatio : Tendsto (fun k : ℕ => (P k : ℝ) / (N k : ℝ)) atTop (𝓝 c))
    (L : (k : ℕ) → Ω → Matrix (Fin (N k)) (Fin (P k)) ℝ)
    (hLmeas : ∀ k : ℕ, Measurable (L k))
    (hL : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (N k) × Fin (P k)) (ω : Ω) => L k ω ij.1 ij.2) μ ∧
      ∀ (i : Fin (N k)) (j : Fin (P k)),
        Measure.map (fun ω : Ω => L k ω i j) μ = gaussianReal 0 1)
    (phi : BoundedContinuousFunction NNReal ℝ),
    TendstoInMeasure μ
      (fun (k : ℕ) (ω : Ω) => Matrix.trace (spectralFunction phi (L k ω)) / (P k : ℝ))
      atTop (fun _ : Ω => ∫ x : ℝ, extendNonneg phi x ∂(Statlib.RandomMatrix.Vocabulary.mpMeasure c)) := by
  /- @proof-region region.target-node.session.c16f1a543f298577 begin -/
  classical
  intro Ω _ μ _ N P hNpos hPpos hNinf c hc hRatio L hLmeas hL phi
  let T := fun k ω => Matrix.trace (spectralFunction phi (L k ω)) / (P k : ℝ)
  let I := ∫ x : ℝ, extendNonneg phi x ∂(mpMeasure c)
  change TendstoInMeasure μ T atTop (fun _ : Ω => I)
  have hTm : ∀ k, Measurable (T k) := open scoped Matrix.Norms.L2Operator in by
    intro k
    let X := Matrix (Fin (N k)) (Fin (P k)) ℝ
    let A := Matrix (Fin (P k)) (Fin (P k)) ℝ
    letI : Nonempty (Fin (P k)) := ⟨⟨0, hPpos k⟩⟩
    letI : CStarRing A := Matrix.instCStarRing
    letI : NormOneClass A := ⟨CStarRing.norm_one⟩
    let S : X → A := sampleCovariance
    have hS : Continuous S := by
      change Continuous (fun M : X => (N k : ℝ)⁻¹ • (Mᵀ * M))
      fun_prop
    have hHerm (M : X) : (S M).IsHermitian := by
      apply Matrix.PosSemidef.isHermitian
      simpa only [S, sampleCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self M).smul
          (a := (N k : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg (N k)))
    have hf : Continuous (extendNonneg phi) := phi.continuous.comp continuous_real_toNNReal
    have hspec (M : X) : ∀ᶠ M' in 𝓝 M, spectrum ℝ (S M') ⊆
        Metric.closedBall 0 (‖S M‖ + 1) := by
      have hlt : ∀ᶠ M' in 𝓝 M, ‖S M'‖ < ‖S M‖ + 1 :=
        hS.norm.continuousAt.eventually (eventually_lt_nhds (by linarith : ‖S M‖ < ‖S M‖ + 1))
      filter_upwards [hlt] with M' hM'
      exact (spectrum.subset_closedBall_norm (S M')).trans
        (Metric.closedBall_subset_closedBall hM'.le)
    have hConj (U : unitary A) (D : A) : ‖(U : A) * D * star (U : A)‖ = ‖D‖ := by
      have hU : star (U : A) * (U : A) = 1 := U.property.1
      have hnU : ‖(U : A)‖ = 1 := by
        have h := CStarRing.norm_star_mul_self (x := (U : A))
        rw [hU, NormOneClass.norm_one] at h
        nlinarith [norm_nonneg (U : A)]
      have hnUs : ‖star (U : A)‖ = 1 := by
        change ‖(U : A).conjTranspose‖ = 1
        rw [Matrix.l2_opNorm_conjTranspose, hnU]
      have bound (D' : A) : ‖(U : A) * D' * star (U : A)‖ ≤ ‖D'‖ := by
        calc
          _ ≤ ‖(U : A) * D'‖ * ‖star (U : A)‖ := norm_mul_le _ _
          _ ≤ ‖(U : A)‖ * ‖D'‖ * ‖star (U : A)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = _ := by rw [hnU, hnUs, one_mul, mul_one]
      refine le_antisymm (bound D) ?_
      calc
        ‖D‖ = ‖star (U : A) * ((U : A) * D * star (U : A)) * (U : A)‖ := by
          congr 1
          rw [← mul_assoc (star (U : A)) ((U : A) * D) (star (U : A)),
            ← mul_assoc (star (U : A)) (U : A) D, hU, one_mul, mul_assoc D, hU, mul_one]
        _ ≤ ‖star (U : A) * ((U : A) * D * star (U : A))‖ * ‖(U : A)‖ := norm_mul_le _ _
        _ ≤ ‖star (U : A)‖ * ‖(U : A) * D * star (U : A)‖ * ‖(U : A)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = _ := by rw [hnU, hnUs, one_mul, mul_one]
    have hC : Continuous (fun M : X => cfc (extendNonneg phi) (S M)) := by
      letI : IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint := by
        constructor
        intro M hM
        have hH := hM.isHermitian
        let e (i : Fin (P k)) : spectrum ℝ M :=
          ⟨hH.eigenvalues i, hH.spectrum_real_eq_range_eigenvalues.symm ▸ ⟨i, rfl⟩⟩
        have he : Function.Surjective e := by
          rintro ⟨x, hx⟩
          rw [hH.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i, hi⟩ := hx
          exact ⟨i, Subtype.ext hi⟩
        have hnorm (f : C(↑(spectrum ℝ M), ℝ)) : ‖cfcHom hM f‖ = ‖f‖ := by
          rw [cfcHom_eq_cfc_extend (fun _ => 0) hM f, hH.cfc_eq]
          have hdiag : hH.cfc (Function.extend Subtype.val (⇑f) (fun _ => 0)) =
              (hH.eigenvectorUnitary : A) * Matrix.diagonal (fun i => f (e i)) *
                star (hH.eigenvectorUnitary : A) := by
            have hv : (RCLike.ofReal ∘ Function.extend Subtype.val (⇑f) (fun _ => 0) ∘
                hH.eigenvalues : Fin (P k) → ℝ) = fun i => f (e i) := by
              funext i
              change Function.extend Subtype.val (⇑f) (fun _ => 0) (e i).val = f (e i)
              exact (show Function.Injective (Subtype.val : spectrum ℝ M → ℝ) from
                fun _ _ h => Subtype.ext h).extend_apply f (fun _ => 0) (e i)
            unfold Matrix.IsHermitian.cfc
            rw [hv]
            rfl
          rw [hdiag, hConj hH.eigenvectorUnitary, Matrix.l2_opNorm_diagonal]
          refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 ?_)
            ((ContinuousMap.norm_le f (norm_nonneg _)).2 ?_)
          · exact fun i => f.norm_coe_le_norm (e i)
          · intro x
            obtain ⟨i, rfl⟩ := he x
            exact norm_le_pi_norm (fun i => f (e i)) i
        apply Isometry.of_dist_eq
        intro f g
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]
      refine Continuous.cfc (s := fun M => Metric.closedBall 0 (‖S M‖ + 1))
        (extendNonneg phi) hS (fun _ => isCompact_closedBall _ _) hspec
        (fun _ => hf.continuousOn) (fun M => (hHerm M).isSelfAdjoint)
    have hEq (M : X) : spectralFunction phi M = cfc (extendNonneg phi) (S M) :=
      ((hHerm M).cfc_eq _).symm
    have hTrace : Continuous (fun M : X => Matrix.trace (spectralFunction phi M)) := by
      simp only [hEq]
      unfold Matrix.trace
      fun_prop
    exact (hTrace.measurable.comp (hLmeas k)).div_const _
  have hPinf : Tendsto P atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hr : ∀ᶠ k in atTop, c / 2 < (P k : ℝ) / (N k : ℝ) :=
      (tendsto_order.1 hRatio).1 (c / 2) (by linarith)
    have hn : ∀ᶠ k in atTop, ⌈(b : ℝ) / (c / 2)⌉₊ ≤ N k :=
      tendsto_atTop.1 hNinf _
    filter_upwards [hr, hn] with k hk hk'
    have hn0 : (0 : ℝ) < N k := by exact_mod_cast hNpos k
    have hc2 : 0 < c / 2 := by positivity
    have hb : (b : ℝ) / (c / 2) ≤ N k :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk')
    have hb' := (div_le_iff₀ hc2).mp hb
    have hp' := (lt_div_iff₀ hn0).mp hk
    exact_mod_cast (show (b : ℝ) ≤ P k by linarith)
  rw [Statlib.StatFoundation.Convergence.tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let a := fun k => μ.real {ω | ε ≤ dist (T k ω) I}
  change Tendsto a atTop (𝓝 0)
  by_contra hnlim
  have hbad : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k in atTop, δ ≤ a k := by
    by_contra h
    push_neg at h
    apply hnlim
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun k => hb.trans_le ?_, ?_⟩
    · dsimp [a]
      positivity
    · exact h
  obtain ⟨δ, hδ, hfreq⟩ := hbad
  obtain ⟨u, hu, hub⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨v, hv, hvN⟩ := strictMono_subseq_of_tendsto_atTop (hNinf.comp hu.tendsto_atTop)
  let s := u ∘ v
  let d := N ∘ s
  have hs : StrictMono s := hu.comp hv
  have hd : StrictMono d := hvN
  have hsb (j : ℕ) : δ ≤ a (s j) := hub (v j)
  have hsae : ∀ᵐ ω ∂μ, Tendsto (fun j => T (s j) ω) atTop (𝓝 I) := by
    let q₀ := fun n : ℕ => max 1 ⌊c * (n : ℝ)⌋₊
    let Q := fun n : ℕ => if h : n ∈ Set.range d then P (s (Classical.choose h)) else q₀ n
    have hQpos (n : ℕ) : 0 < Q n := by
      dsimp only [Q]
      split
      · exact hPpos _
      · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hj (n : ℕ) (h : n ∈ Set.range d) : d (Classical.choose h) = n :=
      Classical.choose_spec h
    have hQeq (j : ℕ) : Q (d j) = P (s j) := by
      have h : d j ∈ Set.range d := ⟨j, rfl⟩
      rw [show Q (d j) = P (s (Classical.choose h)) by exact dif_pos h,
        hd.injective (hj (d j) h)]
    have hq₀ : Tendsto (fun n : ℕ => (q₀ n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
      have hf : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℕ)) atTop atTop :=
        tendsto_nat_floor_mul_atTop c hc
      have ht := (tendsto_nat_floor_mul_div_atTop hc.le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      apply ht.congr'
      filter_upwards [tendsto_atTop.1 hf 1] with n hn
      simp [q₀, max_eq_right hn]
    have hQlim : Tendsto (fun n : ℕ => (Q n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
      intro U hU
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((hRatio.comp hs.tendsto_atTop).eventually hU)
      change ∀ᶠ n in atTop, (Q n : ℝ) / (n : ℝ) ∈ U
      refine ((eventually_ge_atTop (d j₀)).and (hq₀.eventually hU)).mono ?_
      intro n hn
      change (Q n : ℝ) / (n : ℝ) ∈ U
      by_cases h : n ∈ Set.range d
      · obtain ⟨j, rfl⟩ := h
        rw [hQeq]
        exact hj₀ j (by by_contra! hh; exact (not_lt_of_ge hn.1) (hd hh))
      · simpa only [Q, dif_neg h] using hn.2
    have hfill (n : ℕ) : ∃ k, n ≤ N k ∧ Q n ≤ P k :=
      ((tendsto_atTop.1 hNinf n).and (tendsto_atTop.1 hPinf (Q n))).exists
    let r := fun n : ℕ => if h : n ∈ Set.range d then s (Classical.choose h)
      else Classical.choose (hfill n)
    have hre (j : ℕ) : r (d j) = s j := by
      have h : d j ∈ Set.range d := ⟨j, rfl⟩
      rw [show r (d j) = s (Classical.choose h) by exact dif_pos h,
        hd.injective (hj (d j) h)]
    have hrle (n : ℕ) : n ≤ N (r n) ∧ Q n ≤ P (r n) := by
      by_cases h : n ∈ Set.range d
      · obtain ⟨j, rfl⟩ := h
        rw [hre, hQeq]
        exact ⟨le_rfl, le_rfl⟩
      · simpa only [r, dif_neg h] using Classical.choose_spec (hfill n)
    let sub {n p n' p' : ℕ} (hn : n ≤ n') (hp : p ≤ p')
        (A : Matrix (Fin n') (Fin p') ℝ) : Matrix (Fin n) (Fin p) ℝ :=
      Matrix.of fun i j => A (Fin.castLE hn i) (Fin.castLE hp j)
    let B := fun n ω => sub (hrle n).1 (hrle n).2 (L (r n) ω)
    have hBm (n : ℕ) (_ : 0 < n) : Measurable (B n) := by
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro j
      exact ((measurable_pi_apply _).comp (measurable_pi_apply _)).comp (hLmeas (r n))
    have hBg (n : ℕ) (_ : 0 < n) :
        iIndepFun (fun (ij : Fin n × Fin (Q n)) ω => B n ω ij.1 ij.2) μ ∧
        ∀ i j, Measure.map (fun ω => B n ω i j) μ = gaussianReal 0 1 := by
      let e : Fin n × Fin (Q n) → Fin (N (r n)) × Fin (P (r n)) :=
        fun ij => (Fin.castLE (hrle n).1 ij.1, Fin.castLE (hrle n).2 ij.2)
      have he : Function.Injective e := by
        intro a b hab
        ext
        · exact congrArg (fun ij : Fin (N (r n)) × Fin (P (r n)) => ij.1.val) hab
        · exact congrArg (fun ij : Fin (N (r n)) × Fin (P (r n)) => ij.2.val) hab
      exact ⟨iIndepFun.precomp (g := e) he (hL (r n)).1,
        fun i j => (hL (r n)).2 (e (i, j)).1 (e (i, j)).2⟩
    have hsub {n p n' p' : ℕ} (hn : n = n') (hp : p = p')
        (A : Matrix (Fin n') (Fin p') ℝ) :
        Matrix.trace (spectralFunction phi (sub hn.le hp.le A)) / (p : ℝ) =
          Matrix.trace (spectralFunction phi A) / (p' : ℝ) := by
      subst n'
      subst p'
      rfl
    have hTB (j : ℕ) (ω : Ω) :
        Matrix.trace (spectralFunction phi (B (d j) ω)) / (Q (d j) : ℝ) = T (s j) ω := by
      have hn : d j = N (r (d j)) := by rw [hre]; rfl
      have hp : Q (d j) = P (r (d j)) := by rw [hre, hQeq]
      calc
        _ = T (r (d j)) ω := hsub hn hp (L (r (d j)) ω)
        _ = _ := by rw [hre]
    filter_upwards [ext_marcenko_pastur_theorem_gaussian_sample_6515c10a
      μ Q (fun n _ => hQpos n) c hc hQlim B hBm hBg] with ω hω
    have h := ((hω.2 phi).2).comp hd.tendsto_atTop
    simpa only [Function.comp_def, hTB] using h
  have hsm := tendstoInMeasure_of_tendsto_ae_of_measurable_edist
    (f := fun j => T (s j)) (g := fun _ : Ω => I)
    (fun j => (hTm (s j)).edist measurable_const) hsae
  have ha0 : Tendsto (a ∘ s) atTop (𝓝 0) :=
    (Statlib.StatFoundation.Convergence.tendstoInMeasure_iff_measureReal_dist.mp hsm) ε hε
  have hlt : ∀ᶠ j in atTop, a (s j) < δ := ha0.eventually (eventually_lt_nhds hδ)
  obtain ⟨j, hj⟩ := hlt.exists
  exact (not_lt_of_ge (hsb j)) hj
  /- @proof-region region.target-node.session.c16f1a543f298577 end -/

end Statlib.Imported

