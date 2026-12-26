import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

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

theorem paper_a4a7bcc5340e4e499c8f263cf64a53f0
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
    (u v : (k : ℕ) → Fin (P k) → ℝ)
    
    (hu : ∃ Cu : ℝ, ∀ k : ℕ, dotProduct (u k) (u k) ≤ Cu)
    (hv : ∃ Cv : ℝ, ∀ k : ℕ, dotProduct (v k) (v k) ≤ Cv) :
    (∀ phi : BoundedContinuousFunction NNReal ℝ,
      let A := fun (k : ℕ) (ω : Ω) => spectralFunction phi (L k ω)
      TendstoInMeasure μ
        (fun (k : ℕ) (ω : Ω) => dotProduct (u k) (A k ω *ᵥ v k) -
          (Matrix.trace (A k ω) / (P k : ℝ)) * dotProduct (u k) (v k))
        atTop (fun _ : Ω => (0 : ℝ)) ∧
      TendstoInMeasure μ
        (fun (k : ℕ) (ω : Ω) => dotProduct (u k) (A k ω *ᵥ v k) -
          (∫ x : ℝ, extendNonneg phi x ∂mpMeasure c) * dotProduct (u k) (v k))
        atTop (fun _ : Ω => (0 : ℝ))) ∧
    (∀ (kappa : ℝ), 0 < kappa →
      let S := fun (k : ℕ) (ω : Ω) => sampleCovariance (L k ω)
      let G := fun (k : ℕ) (ω : Ω) => (S k ω + kappa • (1 : Matrix (Fin (P k)) (Fin (P k)) ℝ))⁻¹
      TendstoInMeasure μ
        (fun (k : ℕ) (ω : Ω) => dotProduct (u k) (G k ω *ᵥ v k) -
          f1 kappa c * dotProduct (u k) (v k))
        atTop (fun _ : Ω => (0 : ℝ)) ∧
      TendstoInMeasure μ
        (fun (k : ℕ) (ω : Ω) => dotProduct (u k) ((G k ω ^ (2 : ℕ)) *ᵥ v k) -
          (-deriv (fun t : ℝ => f1 t c) kappa) * dotProduct (u k) (v k))
        atTop (fun _ : Ω => (0 : ℝ)) ∧
      TendstoInMeasure μ
        (fun (k : ℕ) (ω : Ω) => dotProduct (u k) ((G k ω * S k ω * G k ω) *ᵥ v k) -
          f2 kappa c * dotProduct (u k) (v k))
        atTop (fun _ : Ω => (0 : ℝ)))
:= by
  /- @proof-region region.root.b42b3e7e1497 begin -/
  have hPreal : Tendsto (fun k => (P k : ℝ)) atTop atTop := by
    have hNreal : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hNinf
    have hlarge : Tendsto (fun k => (c / 2) * (N k : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop.2 fun b => ?_
      filter_upwards [hNreal.eventually_ge_atTop (b / (c / 2))] with k hk
      have hhalf : 0 < c / 2 := by positivity
      simpa only [mul_comm (c / 2)] using (div_le_iff₀ hhalf).1 hk
    refine tendsto_atTop_mono' atTop ?_ hlarge
    filter_upwards [hRatio.eventually_const_lt (show c / 2 < c by linarith)] with k hk
    exact (le_div_iff₀ (show 0 < (N k : ℝ) by exact_mod_cast hNpos k)).1 hk.le
  have hTrace (phi : BoundedContinuousFunction NNReal ℝ) :
      TendstoInMeasure μ
        (fun k ω => (spectralFunction phi (L k ω)).trace / (P k : ℝ)) atTop
        (fun _ : Ω => ∫ x : ℝ, extendNonneg phi x ∂mpMeasure c) := by
    exact wishart_trace_tendsto_in_measure_4044a28f μ N P hNpos hPpos hNinf
      c hc hRatio L hLmeas hL phi
  have hTail {f : ℕ → Ω → ℝ} {b : Ω → ℝ} :
      TendstoInMeasure μ f atTop b ↔
        ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ.real {ω | ε ≤ |f k ω - b ω|})
          atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (MeasureTheory.tendstoInMeasure_iff_measureReal_norm (μ := μ) (l := atTop)
        (f := f) (g := b))
  have hTail0 {f : ℕ → Ω → ℝ} :
      TendstoInMeasure μ f atTop (fun _ => 0) ↔
        ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ.real {ω | ε ≤ |f k ω|})
          atTop (𝓝 0) := by
    simpa only [sub_zero] using (hTail (f := f) (b := fun _ => 0))
  have hTransfer {f g e : ℕ → Ω → ℝ}
      (hf : TendstoInMeasure μ f atTop (fun _ => 0))
      (hg : TendstoInMeasure μ g atTop (fun _ => 0))
      (D : ℝ) (hD : 0 < D)
      (hbound : ∀ k ω, |e k ω| ≤ D * (|f k ω| + |g k ω|)) :
      TendstoInMeasure μ e atTop (fun _ => 0) := by
    refine hTail0.2 fun ε hε => ?_
    let δ := ε / (2 * D)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsum := (hTail0.1 hf δ hδ).add (hTail0.1 hg δ hδ)
    rw [zero_add] at hsum
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hsum
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω hω
    change ε ≤ |e k ω| at hω
    change δ ≤ |f k ω| ∨ δ ≤ |g k ω|
    by_contra! h
    have heq : D * (δ + δ) = ε := by dsimp [δ]; field_simp; ring
    have hlt : |f k ω| + |g k ω| < δ + δ := by linarith [h.1, h.2]
    linarith [hbound k ω, mul_lt_mul_of_pos_left hlt hD]
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cv, hCv⟩ := hv
  have hself (k : ℕ) (w : Fin (P k) → ℝ) : 0 ≤ w ⬝ᵥ w := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (w i)]
  let C := 2 * (Cu + Cv)
  have hC : 0 ≤ C := by
    dsimp [C]
    linarith [hself 0 (u 0), hself 0 (v 0), hCu 0, hCv 0]
  have hvec (k : ℕ) :
      (u k + v k) ⬝ᵥ (u k + v k) ≤ C ∧ (u k - v k) ⬝ᵥ (u k - v k) ≤ C ∧
        |u k ⬝ᵥ v k| ≤ C := by
    have hp := hself k (u k + v k)
    have hm := hself k (u k - v k)
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_comm (v k) (u k)] at hp hm ⊢
    dsimp [C]
    refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      linarith [hCu k, hCv k, hC]
  have hPos {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) :
      (sampleCovariance B).PosSemidef := by
    simpa only [sampleCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self B).smul
        (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hSpec (phi : BoundedContinuousFunction NNReal ℝ) {n p : ℕ}
      (B : Matrix (Fin n) (Fin p) ℝ) :
      spectralFunction phi B = cfc (extendNonneg phi) (sampleCovariance B) := by
    rw [(hPos B).isHermitian.cfc_eq]
    rfl
  have hQuad (phi : BoundedContinuousFunction NNReal ℝ)
      (w : (k : ℕ) → Fin (P k) → ℝ) (hw : ∀ k, w k ⬝ᵥ w k ≤ C) :
      TendstoInMeasure μ (fun k ω =>
        w k ⬝ᵥ (spectralFunction phi (L k ω) *ᵥ w k) -
          ((spectralFunction phi (L k ω)).trace / (P k : ℝ)) * (w k ⬝ᵥ w k))
        atTop (fun _ => 0) := by
    refine hTail0.2 fun ε hε => ?_
    let M : ℝ := ⨆ x : NNReal, |phi x|
    let K : ℝ := 2 * C ^ 2 * M ^ 2 / ε ^ 2
    have hlim : Tendsto (fun k => K / (P k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hPreal).const_mul K
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hlim
    refine le_trans (wishart_centered_quadratic_tail_96e45275 μ (N k) (P k)
      (hNpos k) (hPpos k) (L k) (hLmeas k) (hL k) phi (w k) ε hε) ?_
    have hp : 0 < (P k : ℝ) := by exact_mod_cast hPpos k
    have hz : (w k ⬝ᵥ w k) ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (hself k _) hC).2 (hw k)
    change 2 * (w k ⬝ᵥ w k) ^ 2 * M ^ 2 / (((P k : ℝ) + 2) * ε ^ 2) ≤ K / (P k : ℝ)
    calc
      _ ≤ (2 * C ^ 2 * M ^ 2) / (((P k : ℝ) + 2) * ε ^ 2) := by gcongr
      _ = K / ((P k : ℝ) + 2) := by dsimp [K]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [K]; positivity) hp (by linarith)
  have hGeneral (phi : BoundedContinuousFunction NNReal ℝ) :
      let A := fun k ω => spectralFunction phi (L k ω)
      TendstoInMeasure μ (fun k ω => u k ⬝ᵥ (A k ω *ᵥ v k) -
        ((A k ω).trace / (P k : ℝ)) * (u k ⬝ᵥ v k)) atTop (fun _ => 0) ∧
      TendstoInMeasure μ (fun k ω => u k ⬝ᵥ (A k ω *ᵥ v k) -
        (∫ x : ℝ, extendNonneg phi x ∂mpMeasure c) * (u k ⬝ᵥ v k)) atTop (fun _ => 0) := by
    let A := fun k ω => spectralFunction phi (L k ω)
    let t := fun k ω => (A k ω).trace / (P k : ℝ)
    let a := ∫ x : ℝ, extendNonneg phi x ∂mpMeasure c
    let e := fun k ω => u k ⬝ᵥ (A k ω *ᵥ v k) - t k ω * (u k ⬝ᵥ v k)
    have he : TendstoInMeasure μ e atTop (fun _ => 0) := by
      refine hTransfer (hQuad phi (fun k => u k + v k) (fun k => (hvec k).1))
        (hQuad phi (fun k => u k - v k) (fun k => (hvec k).2.1)) 1 (by norm_num) ?_
      intro k ω
      have hHerm : (A k ω).IsHermitian := by
        dsimp [A]
        rw [hSpec]
        exact Matrix.isHermitian_iff_isSelfAdjoint.2 (cfc_predicate _ _)
      have htr : (A k ω)ᵀ = A k ω := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.eq
      have hswap : v k ⬝ᵥ (A k ω *ᵥ u k) = u k ⬝ᵥ (A k ω *ᵥ v k) := by
        rw [Matrix.dotProduct_mulVec, ← htr, Matrix.vecMul_transpose]
        simpa only [htr] using (dotProduct_comm (A k ω *ᵥ v k) (u k))
      let Q := fun w : Fin (P k) → ℝ => w ⬝ᵥ (A k ω *ᵥ w) - t k ω * (w ⬝ᵥ w)
      change |e k ω| ≤ 1 * (|Q (u k + v k)| + |Q (u k - v k)|)
      have hid : 4 * e k ω = Q (u k + v k) - Q (u k - v k) := by
        dsimp only [e, Q]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, dotProduct_add,
          sub_dotProduct, dotProduct_sub, hswap, dotProduct_comm (v k) (u k)]
        ring
      have hh := abs_sub (Q (u k + v k)) (Q (u k - v k))
      rw [← hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hh
      linarith [abs_nonneg (e k ω)]
    have ht : TendstoInMeasure μ (fun k ω => t k ω - a) atTop (fun _ => 0) :=
      hTail0.2 (hTail.1 (hTrace phi))
    refine ⟨he, hTransfer he ht (C + 1) (by linarith) ?_⟩
    intro k ω
    have hid : u k ⬝ᵥ (A k ω *ᵥ v k) - a * (u k ⬝ᵥ v k) =
        e k ω + (t k ω - a) * (u k ⬝ᵥ v k) := by dsimp [e]; ring
    change |u k ⬝ᵥ (A k ω *ᵥ v k) - a * (u k ⬝ᵥ v k)| ≤ _
    rw [hid]
    calc
      _ ≤ |e k ω| + |(t k ω - a) * (u k ⬝ᵥ v k)| := abs_add_le _ _
      _ ≤ (C + 1) * (|e k ω| + |t k ω - a|) := by
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left (hvec k).2.2 (abs_nonneg (t k ω - a)),
          mul_nonneg hC (abs_nonneg (e k ω)), abs_nonneg (t k ω - a)]
  refine ⟨hGeneral, ?_⟩
  intro kappa hkappa
  classical
  let r : NNReal → ℝ := fun x => ((x : ℝ) + kappa)⁻¹
  have hrpos (x : NNReal) : 0 < (x : ℝ) + kappa := by positivity
  have hrnonneg (x : NNReal) : 0 ≤ r x := by
    exact inv_nonneg.mpr (hrpos x).le
  have hrbound (x : NNReal) : r x ≤ kappa⁻¹ := by
    dsimp only [r]
    have hx : 0 ≤ (x : ℝ) := x.property
    gcongr
    linarith
  have hrcont : Continuous r := by
    unfold r
    fun_prop (disch := exact fun x => (hrpos x).ne')
  let phi : BoundedContinuousFunction NNReal ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨r, hrcont⟩ (kappa⁻¹) (by
      intro x y
      change dist (r x) (r y) ≤ kappa⁻¹
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hrnonneg x, hrnonneg y, hrbound x, hrbound y])
  let psi : BoundedContinuousFunction NNReal ℝ := phi ^ (2 : ℕ)
  have hphi (x : ℝ) (hx : 0 ≤ x) : extendNonneg phi x = (x + kappa)⁻¹ := by
    change (max x 0 + kappa)⁻¹ = _
    rw [max_eq_left hx]
  have hpsi (x : ℝ) : extendNonneg psi x = (extendNonneg phi x) ^ 2 := by
    simp [psi, extendNonneg, pow_two]
  have hSspec {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ)
      {x : ℝ} (hx : x ∈ spectrum ℝ (sampleCovariance B)) : 0 ≤ x := by
    rw [(hPos B).isHermitian.spectrum_eq_image_range] at hx
    rcases hx with ⟨_, ⟨j, rfl⟩, rfl⟩
    simpa using (hPos B).eigenvalues_nonneg j
  have hInv {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) :
      let T := sampleCovariance B
      let X := T + kappa • (1 : Matrix (Fin p) (Fin p) ℝ)
      spectralFunction phi B = X⁻¹ ∧ spectralFunction psi B = X⁻¹ ^ (2 : ℕ) ∧
        X * X⁻¹ = 1 := by
    let T := sampleCovariance B
    let X := T + kappa • (1 : Matrix (Fin p) (Fin p) ℝ)
    let f : ℝ → ℝ := fun x => x + kappa
    have hne (x : ℝ) (hx : x ∈ spectrum ℝ T) : f x ≠ 0 := by
      have := hSspec B hx
      dsimp [f]
      positivity
    have ht : IsSelfAdjoint T := Matrix.isHermitian_iff_isSelfAdjoint.1 (hPos B).isHermitian
    have hf : Continuous f := by unfold f; fun_prop
    have hfc : cfc f T = X := by
      change cfc (fun x : ℝ => id x + kappa) T = X
      rw [cfc_add_const kappa id T, cfc_id ℝ T ht, Algebra.algebraMap_eq_smul_one]
    have hfirst : spectralFunction phi B = X⁻¹ := by
      rw [hSpec, Matrix.nonsing_inv_eq_ringInverse, ← hfc, ← cfc_inv f T hne hf.continuousOn ht]
      exact cfc_congr fun x hx => hphi x (hSspec B hx)
    have hcont : ContinuousOn (extendNonneg phi) (spectrum ℝ T) :=
      (hf.continuousOn.inv₀ hne).congr (fun x hx => hphi x (hSspec B hx))
    have hsecond : spectralFunction psi B = X⁻¹ ^ (2 : ℕ) := by
      rw [← hfirst, hSpec psi, hSpec phi, ← cfc_pow (extendNonneg phi) 2 T hcont ht]
      exact cfc_congr fun x _ => hpsi x
    have hm : X * X⁻¹ = 1 := by
      rw [← hfirst, hSpec phi, ← hfc, ← cfc_mul f (extendNonneg phi) T hf.continuousOn hcont]
      calc
        _ = cfc (1 : ℝ → ℝ) T := cfc_congr (by
          intro x hx
          change f x * extendNonneg phi x = 1
          rw [hphi x (hSspec B hx)]
          change f x * (f x)⁻¹ = 1
          field_simp [hne x hx])
        _ = 1 := cfc_one ℝ T ht
    exact ⟨hfirst, hsecond, hm⟩
  have hmp : mpMeasure c (Set.Iio (0 : ℝ)) = 0 := by
    unfold mpMeasure
    rw [Measure.add_apply]
    have hdir : Measure.dirac (0 : ℝ) (Set.Iio 0) = 0 := by
      rw [Measure.dirac_apply]
      simp
    have hdens : (volume.withDensity (fun x => ENNReal.ofReal
        (Statlib.RandomMatrix.Vocabulary.mpDensity c x))) (Set.Iio 0) = 0 := by
      rw [withDensity_apply _ measurableSet_Iio]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Iio (0 : ℝ)) measurableSet_Iio] with x hx
      have hx' : x < 0 := hx
      have he : 0 ≤ Statlib.RandomMatrix.Vocabulary.mpLowerEdge c := by
        unfold Statlib.RandomMatrix.Vocabulary.mpLowerEdge
        positivity
      have hn : ¬ Statlib.RandomMatrix.Vocabulary.mpLowerEdge c < x := by linarith
      simp [Statlib.RandomMatrix.Vocabulary.mpDensity, hn]
    rw [hdens, Measure.smul_apply, hdir]
    simp
  have ha : ∀ᵐ x ∂mpMeasure c, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le] using hmp
  have hphiInt : (∫ x : ℝ, extendNonneg phi x ∂mpMeasure c) = f1 kappa c := by
    unfold f1
    apply integral_congr_ae
    filter_upwards [ha] with x hx using hphi x hx
  have hpsiInt : (∫ x : ℝ, extendNonneg psi x ∂mpMeasure c) =
      -deriv (fun t => f1 t c) kappa := by
    letI : IsProbabilityMeasure (mpMeasure c) := Statlib.RandomMatrix.mpMeasure_isProbabilityMeasure c hc
    have hd := (nonnegative_resolvent_integral_derivative_04c76512
      (mpMeasure c) hmp kappa hkappa).deriv
    change deriv (fun t => f1 t c) kappa = _ at hd
    rw [hd, neg_neg]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hpsi, hphi x hx, inv_pow]
  let S := fun k ω => sampleCovariance (L k ω)
  let G := fun k ω => (S k ω + kappa • (1 : Matrix (Fin (P k)) (Fin (P k)) ℝ))⁻¹
  have hG (k : ℕ) (ω : Ω) : spectralFunction phi (L k ω) = G k ω :=
    (hInv (L k ω)).1
  have hG2 (k : ℕ) (ω : Ω) : spectralFunction psi (L k ω) = G k ω ^ (2 : ℕ) :=
    (hInv (L k ω)).2.1
  let E1 := fun k ω => u k ⬝ᵥ (G k ω *ᵥ v k) - f1 kappa c * (u k ⬝ᵥ v k)
  let E2 := fun k ω => u k ⬝ᵥ ((G k ω ^ (2 : ℕ)) *ᵥ v k) -
    (-deriv (fun t => f1 t c) kappa) * (u k ⬝ᵥ v k)
  have hE1 : TendstoInMeasure μ E1 atTop (fun _ => 0) := by
    simpa only [hG, hphiInt, E1] using (hGeneral phi).2
  have hE2 : TendstoInMeasure μ E2 atTop (fun _ => 0) := by
    simpa only [hG2, hpsiInt, E2] using (hGeneral psi).2
  refine ⟨hE1, hE2, hTransfer hE1 hE2 (1 + kappa) (by linarith) ?_⟩
  intro k ω
  have hmul : (S k ω + kappa • 1) * G k ω = 1 := (hInv (L k ω)).2.2
  have hprod : G k ω * S k ω * G k ω = G k ω - kappa • (G k ω ^ (2 : ℕ)) := by
    have hdecomp : S k ω * G k ω = 1 - kappa • G k ω := by
      rw [← hmul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_sub_cancel_right]
    rw [mul_assoc, hdecomp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, pow_two]
  have hid : u k ⬝ᵥ ((G k ω * S k ω * G k ω) *ᵥ v k) - f2 kappa c * (u k ⬝ᵥ v k) =
      E1 k ω - kappa * E2 k ω := by
    rw [hprod, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    change _ - kappa * (u k ⬝ᵥ ((G k ω ^ (2 : ℕ)) *ᵥ v k)) - f2 kappa c * (u k ⬝ᵥ v k) = _
    dsimp [E1, E2, f2]
    ring
  change |u k ⬝ᵥ ((G k ω * S k ω * G k ω) *ᵥ v k) - f2 kappa c * (u k ⬝ᵥ v k)| ≤ _
  rw [hid]
  calc
    _ ≤ |E1 k ω| + |kappa * E2 k ω| := abs_sub _ _
    _ ≤ (1 + kappa) * (|E1 k ω| + |E2 k ω|) := by
      rw [abs_mul, abs_of_nonneg hkappa.le]
      nlinarith [mul_nonneg hkappa.le (abs_nonneg (E1 k ω)), abs_nonneg (E2 k ω)]
  /- @proof-region region.root.b42b3e7e1497 end -/

end Statlib.Imported

