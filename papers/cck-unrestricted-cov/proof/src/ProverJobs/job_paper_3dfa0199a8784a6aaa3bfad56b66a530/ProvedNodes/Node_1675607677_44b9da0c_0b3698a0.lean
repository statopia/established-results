import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3381606102_ef4e0d2d_5c066417
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3900280040_c2bc98f1_b50d00d6
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_659668353_6049ce4d_8f0b857b
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_961264858_b3e416ed_96e4a459

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem paired_drift_44b9da0c : ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type*} [mAmbient : MeasurableSpace S]
        (P : Measure S) [IsProbabilityMeasure P]
        (n p r : ℕ) (hp : 0 < p)
        (R : Matrix (Fin (p + p)) (Fin r) ℝ)
        (hrows : ∀ j : Fin (p + p), (∑ d : Fin r, (R j d) ^ (2 : ℕ)) = 1)
        (ell delta kappa t C0 : ℝ)
        (hell : 0 < ell) (hdelta : 0 < delta) (hkappa : 0 < kappa)
        (ht : 0 < t) (ht_half : t ≤ (1 : ℝ) / 2)
        (eta : Fin n → S → Fin (p + p) → ℝ)
        (heta_meas : ∀ i : Fin n, Measurable (eta i))
        (heta_indep : iIndepFun eta P)
        (heta_center : ∀ i : Fin n, (∫ s : S, eta i s ∂P) = 0)
        (heta_bound : ∀ i : Fin n, ∀ᵐ s ∂P, ‖eta i s‖ ≤ delta)
        (heta_second : ∀ j k : Fin (p + p),
          (∑ i : Fin n, (∫ s : S, eta i s j * eta i s k ∂P)) = (R * R.transpose) j k)
        (B : Fin n → S → Bool)
        (hB_meas : ∀ i : Fin n, Measurable (B i))
        (hB_indep : iIndepFun B P)
        (htuples_indep : IndepFun (fun (s : S) (i : Fin n) => eta i s)
          (fun (s : S) (i : Fin n) => B i s) P)
        (hretention : ∀ i : Fin n,
          P.real {s : S | B i s = true} = (1 - t) / (1 + t) ^ (2 : ℕ))
        (I : Fin 2 → Finset (Fin n))
        (hI_disjoint : Disjoint (I 0) (I 1))
        (hI_cover : I 0 ∪ I 1 = Finset.univ)
        (Y : S → Fin (p + p) → ℝ) (hY : Measurable Y)
        
        {SG : Type*} {SE : Type*} [MeasurableSpace SG] [MeasurableSpace SE]
        (QG : Measure SG) (QE : Measure SE) [IsProbabilityMeasure QG] [IsProbabilityMeasure QE]
        (G : SG → Fin r → ℝ) (hG : Measurable G) (hGaussian : IsGaussian (Measure.map G QG))
        (hG_mean : (∫ g : SG, G g ∂QG) = 0)
        (hG_cov : ∀ a b : Fin r,
          covariance (fun g : SG => G g a) (fun g : SG => G g b) QG =
            (1 : Matrix (Fin r) (Fin r) ℝ) a b)
        (shock : Option (Fin (p + p)) → SE → ℝ)
        (hshock_meas : ∀ i : Option (Fin (p + p)), Measurable (shock i))
        (hshock_indep : iIndepFun shock QE)
        (hshock_exp : ∀ i : Option (Fin (p + p)), Measure.map (shock i) QE = expMeasure 1),
        let J := Fin (p + p)
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        delta * L ≤ 1 →
        let Fsub (l : Fin 2) : MeasurableSpace S :=
          ⨆ idx : {i : Fin n // i ∈ I l},
            MeasurableSpace.comap (fun s : S => (eta idx.val s, B idx.val s)) inferInstance
        let Mpart (l : Fin 2) (s : S) (j : J) : ℝ :=
          (1 + t) * ∑ i ∈ I l, (if B i s = true then (1 : ℝ) else 0) * eta i s j
        let M (s : S) : J → ℝ := Mpart 0 s + Mpart 1 s
        let F (x : J → ℝ) : ℝ := (1 + ∑ j : J, Real.exp (x j / ell))⁻¹
        let pi (j : J) (x : J → ℝ) : ℝ := F x * Real.exp (x j / ell)
        let w (j : J) (x : J → ℝ) : ℝ := F x * pi j x / ell
        let A (e : SE) (j : J) : ℝ := ell * Real.log (shock (some j) e / shock none e)
        (∀ x : J → ℝ, F x = QE.real {e : SE | (⨆ j : J, x j - A e j) ≤ 0}) →
        let U (x : J → ℝ) : ℝ := -(∫ g : SG, F (x + Real.sqrt t • R.mulVec (G g)) ∂QG)
        let face (j : J) (x : J → ℝ) : ℝ := fderiv ℝ U x (Pi.single j (1 : ℝ))
        let q (x : J → ℝ) : ℝ := ∑ j : J, face j x
        ∀ (K : (l : Fin 2) → @Kernel S (J → ℝ) (Fsub l) inferInstance)
          (hK : ∀ l : Fin 2, @IsMarkovKernel S (J → ℝ) (Fsub l) inferInstance (K l)),
          (∀ (l : Fin 2) (D : Set (J → ℝ)) (H : Set S),
            MeasurableSet D → @MeasurableSet S (Fsub l) H →
            (@lintegral S mAmbient (P.restrict H)
              (fun s : S => (@Kernel.toFun S (J → ℝ) (Fsub l) inferInstance (K l) s) D)) =
              P (H ∩ Y ⁻¹' D)) →
          (∀ᵐ s ∂P, ∀ l : Fin 2,
            let law := @Kernel.toFun S (J → ℝ) (Fsub l) inferInstance (K l) s
            (∀ (z : J → ℝ) (lo width : ℝ), 0 < width →
              law.real {y : J → ℝ | (⨆ j : J, y j + z j) ∈ Set.Icc lo (lo + width)} ≤
                C0 * kappa * width) ∧
            (∀ z : J → ℝ, (∫ y : J → ℝ, (∑ j : J, w j (y + z)) ∂law) ≤ C0 * kappa)) →
          (∫ s : S, |fderiv ℝ q (Y s) (M s)| ∂P) ≤
            C * C0 * kappa * L * ((Real.sqrt t)⁻¹ + delta / ell) := by
  /- @proof-region region.target-node.session.e7be8509dd1411cd begin -/
  obtain ⟨Cr, hCr, hRidge⟩ := gaussian_ridge_shell_6049ce4d
  refine ⟨500 * (1 + Cr) ^ 2, by positivity, ?_⟩
  intro S ms P hP n p r hp R hRows ell delta kappa t C0 hell hdelta hkappa ht0 ht_half
    eta heta_meas heta_indep heta_center heta_bound heta_cov mask hmask_meas
    hmask_indep hmask_eta hmask_law I hDisjoint hCover Y hY SG SE mSG mSE Q PE hQ hPE
    G hG hG_gauss hG_center hG_cov shock hshock_meas hshock_indep hshock_law
    J L hsmall Fsub Mpart M F pi weight A hrepr U face q K hKprob hKlaw hconditional
  let Omega : Matrix J J ℝ := R * R.transpose
  let law (l : Fin 2) (s : S) : Measure (J → ℝ) := K l s
  have hrows (j : J) : dotProduct (R j) (R j) = 1 := by
    simpa only [dotProduct, pow_two] using hRows j
  have hm : 0 < p + p := by omega
  let j₀ : Fin (p + p) := ⟨0, hm⟩
  have hr : 0 < r := by
    by_contra! hz
    have hz' : r = 0 := by omega
    subst r
    simpa [dotProduct] using hrows j₀
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (Real.exp 1 * (p : ℝ))
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp 1 * (p : ℝ)) :=
        Real.strictMonoOn_log.monotoneOn (Real.exp_pos _)
          (mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hpR))
          (by simpa using mul_le_mul_of_nonneg_left hpR (Real.exp_pos (1 : ℝ)).le)
  have hsup (u : J → ℝ) : sSup (Set.range u) = ⨆ j : J, u j := rfl
  have hRidge' := hRidge Q PE p r R G shock ell t hp hr hell ht0 hrows hG
    hG_gauss hG_center hG_cov hshock_meas hshock_indep hshock_law hrepr
  have hEnvelope (l : Fin 2) := masked_pair_envelope_ef4e0d2d P n p r hp R hRows
    delta t hdelta ht0 ht_half eta heta_meas heta_indep heta_center heta_bound heta_cov mask
    hmask_meas hmask_indep hmask_eta hmask_law (I l)
  obtain ⟨hU, hFace, hMixed⟩ := logistic_gaussian_derivatives_b3e416ed
    Q p r R G ell t hp hr hRows hell ht0 hG hG_gauss hG_center hG_cov
  let e (j : J) : J → ℝ := Pi.single j (1 : ℝ)
  let ridge (j k : J) (y : J → ℝ) : ℝ := -fderiv ℝ (face j) y (e k)
  have hFaceC (j : J) : ContDiff ℝ 1 (face j) :=
    (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hFaceD (j : J) : Differentiable ℝ (face j) := (hFaceC j).differentiable (by norm_num)
  have hqD (y : J → ℝ) : HasFDerivAt q (∑ j : J, fderiv ℝ (face j) y) y :=
    HasFDerivAt.fun_sum (fun j _ => (hFaceD j y).hasFDerivAt)
  have hOmega (j k : J) : Omega j k = dotProduct (R j) (R k) := rfl
  have hOmegaDiag (j : J) : Omega j j = 1 := hrows j
  have hOmegaSym (j k : J) : Omega j k = Omega k j := by
    simp only [hOmega, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hOmegaAbs (j k : J) : |Omega j k| ≤ 1 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R j) (R k)
    rw [hRows j, hRows k, one_mul] at hh
    change (Omega j k) ^ 2 ≤ 1 at hh
    rw [abs_le]
    constructor <;> nlinarith
  have hRidgeSym (j k : J) (y : J → ℝ) : ridge j k y = ridge k j y := by
    by_cases hjk : j = k
    · subst k; rfl
    · change -fderiv ℝ (face j) y (e k) = -fderiv ℝ (face k) y (e j)
      rw [hMixed y j k hjk, hMixed y k j (Ne.symm hjk)]
      apply integral_congr_ae
      filter_upwards with g
      ring
  have hRidgeNonneg (j k : J) (hjk : j ≠ k) (y : J → ℝ) : 0 ≤ ridge j k y := by
    change 0 ≤ -fderiv ℝ (face j) y (e k)
    rw [hMixed y j k hjk]
    apply integral_nonneg
    intro g
    have hF0 (x : J → ℝ) : 0 ≤ F x := by
      change 0 ≤ (1 + ∑ j : J, Real.exp (x j / ell))⁻¹
      exact inv_nonneg.mpr (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le))
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hF0 _))
      (mul_nonneg (hF0 _) (Real.exp_pos _).le))
      (mul_nonneg (hF0 _) (Real.exp_pos _).le)) (sq_nonneg ell)
  have hBasis (v : J → ℝ) : (∑ j : J, v j • e j) = v := by
    ext i
    simp [e, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  have hLinear (T : (J → ℝ) →L[ℝ] ℝ) (v : J → ℝ) : T v = ∑ k : J, v k * T (e k) := by
    conv_lhs => rw [← hBasis v]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hTri (b : J → J → ℝ) (hb : ∀ j, b j j = 0) :
      (∑ j : J, ∑ k : J, b j k) = ∑ j : J, ∑ k ∈ Finset.Ioi j, (b j k + b k j) := by
    have hs (j k : J) : b j k = (if j < k then b j k else 0) + (if k < j then b j k else 0) := by
      rcases lt_trichotomy j k with h | h | h
      · simp [h, not_lt_of_gt h]
      · subst k; simp [hb]
      · simp [h, not_lt_of_gt h]
    calc
      _ = (∑ j : J, ∑ k : J, if j < k then b j k else 0) +
          (∑ j : J, ∑ k : J, if k < j then b j k else 0) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hs j k))
      _ = (∑ j : J, ∑ k : J, if j < k then b j k else 0) +
          (∑ j : J, ∑ k : J, if j < k then b k j else 0) := by
        congr 1
        exact Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_add_distrib, ← ite_add_zero]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp
  let col (j : J) := Omega.mulVec (e j)
  have hCol (j k : J) : col j k = Omega k j := by
    simp only [col, e, Matrix.mulVec_single_one]
    rfl
  have hDrift (v y : J → ℝ) : fderiv ℝ q y v =
      (∑ j : J, v j * fderiv ℝ (face j) y (col j)) -
      (∑ j : J, ∑ k ∈ Finset.Ioi j, (v j + v k) * (1 - Omega j k) * ridge j k y) := by
    let b (j k : J) := v j * (1 - Omega j k) * ridge j k y
    have hb (j : J) : b j j = 0 := by simp [b, hOmegaDiag]
    have hD : fderiv ℝ q y v = -(∑ j : J, ∑ k : J, v j * ridge j k y) := by
      rw [(hqD y).fderiv, ContinuousLinearMap.sum_apply]
      simp only [hLinear (fderiv ℝ (face _) y) v, ← Finset.sum_neg_distrib, ridge, mul_neg, neg_neg]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by
        have hh := hRidgeSym k j y
        change -fderiv ℝ (face k) y (e j) = -fderiv ℝ (face j) y (e k) at hh
        rw [neg_inj.mp hh]))
    have hPair : (∑ j : J, ∑ k : J, b j k) =
        ∑ j : J, ∑ k ∈ Finset.Ioi j, (v j + v k) * (1 - Omega j k) * ridge j k y := by
      rw [hTri b hb]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp only [b, ← hOmegaSym j k, ← hRidgeSym j k y]
      ring
    rw [hD, ← hPair, eq_sub_iff_add_eq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, hLinear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hCol, ← hOmegaSym j k]
    dsimp only [b, ridge]
    ring
  have hLine (f : (J → ℝ) → ℝ) (hf : Differentiable ℝ f) (x : J → ℝ) (j : J) :
      deriv (fun s : ℝ => f (Function.update x j (x j + s))) 0 = fderiv ℝ f x (e j) := by
    have hEq (s : ℝ) : Function.update x j (x j + s) = x + s • e j := by
      ext k
      by_cases hk : k = j
      · subst k; simp [e]
      · simp [e, Function.update_of_ne hk, Pi.single_apply, hk]
    simp only [hEq]
    have hh : HasDerivAt (fun s : ℝ => x + s • e j) (e j) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
    have hh' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e j) := by
      simpa only [zero_smul, add_zero] using (hf x).hasFDerivAt
    exact (hh'.comp_hasDerivAt 0 hh).deriv
  let lift := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let proj (j k : J) := (Submodule.span ℝ ({lift (R j), lift (R k)} :
    Set (EuclideanSpace ℝ (Fin r)))).starProjection
  let radius (z : Fin r → ℝ) := 1 + max (sSup (Set.range (fun j : J => |R.mulVec z j|)))
    (sSup {a : ℝ | ∃ j k : J, j < k ∧ a = ‖proj j k (lift z)‖})
  let B (g : SG) : J → ℝ := Real.sqrt t • R.mulVec (G g)
  let top (y : J → ℝ) (v : SG × SE) := ⨆ j : J, y j + B v.1 j - A v.2 j
  let shell (y : J → ℝ) (v : SG × SE) : ℝ :=
    if 0 < top y v ∧ top y v ≤ Real.sqrt t / radius (G v.1) then radius (G v.1) ^ 2 else 0
  let W (y : J → ℝ) : ℝ := ∑ j : J, ∑ k ∈ Finset.Ioi j,
    (1 - Omega j k) * Real.sqrt (1 + Omega j k) * ridge j k y
  have hMoment : (∫ g : SG, radius (G g) ^ 2 ∂Q) ≤ Cr * L := hRidge'.1
  have hW (y : J → ℝ) : W y ≤ Cr / t * (∫ v : SG × SE, shell y v ∂(Q.prod PE)) := by
    have hLineU (j : J) (x : J → ℝ) :
        deriv (fun s : ℝ => U (Function.update x j (x j + s))) 0 = face j x :=
      hLine U (hU.differentiable (by norm_num)) x j
    have hh := hRidge'.2 y
    change (∑ j : J, ∑ k ∈ Finset.Ioi j, (1 - Omega j k) * Real.sqrt (1 + Omega j k) *
        (-deriv (fun s : ℝ => deriv (fun a : ℝ => U
          (Function.update (Function.update y k (y k + s)) j
            (Function.update y k (y k + s) j + a))) 0) 0)) ≤ _ at hh
    have hLineFace (j k : J) : deriv (fun s : ℝ => face j (Function.update y k (y k + s))) 0 =
        fderiv ℝ (face j) y (e k) := hLine (face j) (hFaceD j) y k
    simpa only [hLineU, hLineFace, W, ridge] using hh
  let Z (l : Fin 2) (s : S) := ⨆ jk : J × J,
    |Mpart l s jk.1 + Mpart l s jk.2| / (Real.sqrt ((1 + Omega jk.1 jk.2) / L) + 4 * delta)
  have hZ0 (l : Fin 2) (s : S) : 0 ≤ Z l s := (hEnvelope l).1 s
  have hZm (l : Fin 2) : @Measurable S ℝ (Fsub l) inferInstance (Z l) := (hEnvelope l).2.1
  have hZi (l : Fin 2) : Integrable (Z l) P := (hEnvelope l).2.2.1
  have hZE (l : Fin 2) : (∫ s : S, Z l s ∂P) ≤ 7 * L := (hEnvelope l).2.2.2.1
  have hOmegaLo (j k : J) : -1 ≤ Omega j k := (abs_le.mp (hOmegaAbs j k)).1
  have hOmegaHi (j k : J) : Omega j k ≤ 1 := (abs_le.mp (hOmegaAbs j k)).2
  have hPairEnvelope (l : Fin 2) (s : S) (j k : J) :
      |Mpart l s j + Mpart l s k| ≤ Z l s * (Real.sqrt (1 + Omega j k) / Real.sqrt L + 4 * delta) := by
    rw [← Real.sqrt_div (by linarith [hOmegaLo j k])]
    exact (hEnvelope l).2.2.2.2 s j k
  have hL0 : 0 < L := by linarith
  have hSqrtL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hCoordEnvelope (l : Fin 2) (s : S) (j : J) :
      |Mpart l s j| ≤ 3 * Z l s / Real.sqrt L := by
    have hh := hPairEnvelope l s j j
    rw [hOmegaDiag, (by norm_num : (1 : ℝ) + 1 = 2), ← two_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hh
    have hsl : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
    have hhL : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt hL0.le]
    have hd : delta * Real.sqrt L ≤ 1 := (mul_le_mul_of_nonneg_left hhL hdelta.le).trans hsmall
    have htwo : Real.sqrt (2 : ℝ) ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    apply (le_div_iff₀ hSqrtL).2
    have hmul := mul_le_mul_of_nonneg_right hh hSqrtL.le
    calc
      |Mpart l s j| * Real.sqrt L ≤ (Z l s * (Real.sqrt 2 + 4 * (delta * Real.sqrt L))) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        convert hmul using 1 <;> field_simp <;> ring
      _ ≤ 3 * Z l s := by
        have hb : Real.sqrt 2 + 4 * (delta * Real.sqrt L) ≤ 6 := by linarith
        linarith [mul_le_mul_of_nonneg_left hb (hZ0 l s)]
  have hSupC {ι : Type} [Fintype ι] [Nonempty ι] {X : Type} [TopologicalSpace X]
      (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ⨆ i, f i x) := by
    have hh := Continuous.finset_sup' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun i _ => hf i)
    convert hh using 1
    funext x
    rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
  haveI : Nonempty J := ⟨j₀⟩
  haveI : Nonempty {jk : J × J // jk.1 < jk.2} := by
    have h2 : 1 < p + p := by omega
    exact ⟨⟨(j₀, ⟨1, h2⟩), by change 0 < (1 : ℕ); norm_num⟩⟩
  have hProjRange (z : Fin r → ℝ) :
      {a : ℝ | ∃ j k : J, j < k ∧ a = ‖proj j k (lift z)‖} =
      Set.range (fun jk : {jk : J × J // jk.1 < jk.2} => ‖proj jk.val.1 jk.val.2 (lift z)‖) := by
    ext a
    constructor
    · rintro ⟨j, k, hjk, rfl⟩
      exact ⟨⟨(j,k), hjk⟩, rfl⟩
    · rintro ⟨⟨⟨j,k⟩,hjk⟩, rfl⟩
      exact ⟨j,k,hjk,rfl⟩
  have hRG : Continuous (fun z : Fin r → ℝ => R.mulVec z) := continuous_const.matrix_mulVec continuous_id
  have hRadiusC : Continuous radius := by
    unfold radius
    simp only [hProjRange]
    apply continuous_const.add
    apply Continuous.max
    · exact hSupC _ (fun j => ((continuous_apply j).comp hRG).abs)
    · apply hSupC
      intro jk
      exact ((proj jk.val.1 jk.val.2).continuous.comp (PiLp.continuous_toLp 2 _)).norm
  have hRadius (z : Fin r → ℝ) (j : J) : |R.mulVec z j| + 1 ≤ radius z := by
    have h1 := le_csSup (Set.finite_range (fun k : J => |R.mulVec z k|)).bddAbove
      (Set.mem_range_self j)
    have h2 := le_max_left (sSup (Set.range (fun k : J => |R.mulVec z k|)))
      (sSup {a : ℝ | ∃ j k : J, j < k ∧ a = ‖proj j k (lift z)‖})
    change |R.mulVec z j| + 1 ≤ 1 + _
    linarith
  have hRadiusOne (z : Fin r → ℝ) : 1 ≤ radius z := by linarith [hRadius z j₀, abs_nonneg (R.mulVec z j₀)]
  have hRadiusUpper (z : Fin r → ℝ) : radius z ≤ 1 + ‖lift z‖ := by
    have hz : ‖lift z‖ = Real.sqrt (∑ i : Fin r, z i ^ 2) := by
      rw [PiLp.norm_eq_of_L2]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by change ‖z i‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs])
    have hRow (j : J) : |R.mulVec z j| ≤ ‖lift z‖ := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R j) z
      rw [hRows j, one_mul] at hh
      change (R.mulVec z j) ^ 2 ≤ _ at hh
      rw [hz, ← Real.sqrt_sq_eq_abs (R.mulVec z j)]
      exact Real.sqrt_le_sqrt hh
    change 1 + max _ _ ≤ 1 + ‖lift z‖
    apply add_le_add_right
    apply max_le
    · exact csSup_le ⟨_, Set.mem_range_self j₀⟩ (by rintro _ ⟨j, rfl⟩; exact hRow j)
    · rw [hProjRange]
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨jk, rfl⟩
      exact Submodule.norm_starProjection_apply_le _ _
  have hRi2 : Integrable (fun g => radius (G g) ^ 2) Q := by
    have hmG : MemLp G 2 Q := (memLp_map_measure_iff
      (g := id) continuous_id.aestronglyMeasurable hG.aemeasurable).1
      (IsGaussian.memLp_id (Measure.map G Q) 2 (by norm_num))
    have hBoundLp : MemLp (fun g : SG => 1 + Real.sqrt (r : ℝ) * ‖G g‖) 2 Q :=
      (memLp_const (1 : ℝ)).add (hmG.norm.const_mul _)
    apply hBoundLp.integrable_sq.mono' ((hRadiusC.measurable.comp hG).pow_const 2).aestronglyMeasurable
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (show 0 ≤ radius (G g) from zero_le_one.trans (hRadiusOne (G g))) ?_ 2
    apply (hRadiusUpper _).trans
    apply add_le_add_right
    rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg (G g)), ← Real.sqrt_mul (Nat.cast_nonneg r)]
    apply Real.sqrt_le_sqrt
    calc
      (∑ i : Fin r, ‖(lift (G g)).ofLp i‖ ^ 2) ≤ ∑ _i : Fin r, ‖G g‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (G g) i) 2
      _ = _ := by simp
  let Rad (g : SG) := radius (G g)
  have hRadm : Measurable Rad := hRadiusC.measurable.comp hG
  have hRad0 (g : SG) : 0 ≤ Rad g := zero_le_one.trans (hRadiusOne (G g))
  have hRi : Integrable Rad Q := by
    apply hRi2.mono' hRadm.aestronglyMeasurable
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (hRad0 g)]
    exact le_self_pow₀ (hRadiusOne (G g)) (by norm_num : (2 : ℕ) ≠ 0)
  have hRadMean : (∫ g, Rad g ∂Q) ≤ (1 + Cr) * Real.sqrt L := by
    let d := Real.sqrt (Cr * L)
    have hd : 0 < d := Real.sqrt_pos.2 (mul_pos hCr hL0)
    have hd2 : d ^ 2 = Cr * L := Real.sq_sqrt (mul_nonneg hCr.le hL0.le)
    have hM : Integrable (fun g => 2 * d * Rad g) Q := hRi.const_mul _
    have hmono : (∫ g, 2 * d * Rad g ∂Q) ≤ ∫ g, Rad g ^ 2 + d ^ 2 ∂Q :=
      integral_mono hM (hRi2.add (integrable_const _)) (fun g => by
        change 2 * d * Rad g ≤ Rad g ^ 2 + d ^ 2
        nlinarith [sq_nonneg (Rad g - d)])
    rw [integral_const_mul, integral_add hRi2 (integrable_const _), integral_const] at hmono
    simp only [probReal_univ, one_smul] at hmono
    have h1 : (∫ g, Rad g ∂Q) ≤ d := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * d by positivity)
      nlinarith only [hmono, hMoment, hd2]
    have h2 : Real.sqrt Cr ≤ 1 + Cr := by
      nlinarith [Real.sq_sqrt hCr.le, sq_nonneg (Real.sqrt Cr - 1)]
    exact h1.trans (by dsimp [d]; rw [Real.sqrt_mul hCr.le]; gcongr)
  let wsum (x : J → ℝ) := ∑ j : J, weight j x
  have hDen (x : J → ℝ) : 1 ≤ 1 + ∑ j : J, Real.exp (x j / ell) := by
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset J)) =>
      (Real.exp_pos (x j / ell)).le)]
  have hFpos (x : J → ℝ) : 0 < F x := inv_pos.2 (zero_lt_one.trans_le (hDen x))
  have hFle (x : J → ℝ) : F x ≤ 1 := inv_le_one_of_one_le₀ (hDen x)
  have hPi0 (j : J) (x : J → ℝ) : 0 ≤ pi j x := mul_nonneg (hFpos x).le (Real.exp_pos _).le
  have hPiSum (x : J → ℝ) : (∑ j : J, pi j x) ≤ 1 := by
    change (∑ j : J, F x * Real.exp (x j / ell)) ≤ 1
    rw [← Finset.mul_sum]
    change (1 + ∑ j : J, Real.exp (x j / ell))⁻¹ * _ ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (zero_lt_one.trans_le (hDen x))).2 (by linarith)
  have hPiLe (j : J) (x : J → ℝ) : pi j x ≤ 1 :=
    (Finset.single_le_sum (fun k _ => hPi0 k x) (Finset.mem_univ j)).trans (hPiSum x)
  have hWeight0 (j : J) (x : J → ℝ) : 0 ≤ weight j x := div_nonneg (mul_nonneg (hFpos x).le (hPi0 j x)) hell.le
  have hWsum0 (x : J → ℝ) : 0 ≤ wsum x := Finset.sum_nonneg (fun j _ => hWeight0 j x)
  have hWsumLe (x : J → ℝ) : wsum x ≤ ell⁻¹ := by
    change (∑ j : J, F x * pi j x / ell) ≤ ell⁻¹
    rw [← Finset.sum_div, ← Finset.mul_sum, ← one_div ell]
    apply div_le_div_of_nonneg_right _ hell.le
    calc
      F x * (∑ j : J, pi j x) ≤ F x * 1 := mul_le_mul_of_nonneg_left (hPiSum x) (hFpos x).le
      _ ≤ 1 := by simpa only [mul_one] using hFle x
  have hWeightLe (j : J) (x : J → ℝ) : weight j x ≤ ell⁻¹ :=
    (Finset.single_le_sum (fun k _ => hWeight0 k x) (Finset.mem_univ j)).trans (hWsumLe x)
  have hFC : Continuous F := by
    apply Continuous.inv₀ _ (fun x => ne_of_gt (zero_lt_one.trans_le (hDen x)))
    fun_prop
  have hPiC (j : J) : Continuous (pi j) := by
    change Continuous (fun x => F x * Real.exp (x j / ell))
    fun_prop
  have hWeightC (j : J) : Continuous (weight j) := by
    change Continuous (fun x => F x * pi j x / ell)
    fun_prop
  have hWsumC : Continuous wsum := by
    change Continuous (fun x => ∑ j : J, weight j x)
    fun_prop
  have hBm : Measurable B := measurable_const.smul (hRG.measurable.comp hG)
  have hAm : Measurable A := by
    apply measurable_pi_iff.2
    intro j
    exact measurable_const.mul ((hshock_meas (some j)).div (hshock_meas none)).log
  have hTopC (z : J → ℝ) : Continuous (fun y : J → ℝ => ⨆ j : J, y j + z j) :=
    hSupC _ (fun j => (continuous_apply j).add continuous_const)
  have hTopM : Measurable (fun a : (J → ℝ) × (SG × SE) => top a.1 a.2) := by
    have hmvec : Measurable (fun a : (J → ℝ) × (SG × SE) => a.1 + (B a.2.1 - A a.2.2)) :=
      measurable_fst.add ((hBm.comp measurable_snd.fst).sub (hAm.comp measurable_snd.snd))
    have hh := (hTopC (0 : J → ℝ)).measurable.comp hmvec
    convert hh using 1
    funext a
    simp only [Function.comp_apply, top, Pi.add_apply, Pi.zero_apply, Pi.sub_apply, add_zero, add_sub_assoc]
  have hShellM : Measurable (fun a : (J → ℝ) × (SG × SE) => shell a.1 a.2) := by
    have hb : Measurable (fun a : (J → ℝ) × (SG × SE) => Rad a.2.1) := hRadm.comp measurable_snd.fst
    exact Measurable.ite ((measurableSet_lt measurable_const hTopM).inter
      (measurableSet_le hTopM (measurable_const.div hb))) (hb.pow_const 2) measurable_const
  have hShell0 (y : J → ℝ) (v : SG × SE) : 0 ≤ shell y v := by
    unfold shell
    split <;> positivity
  have hShellLe (y : J → ℝ) (v : SG × SE) : shell y v ≤ Rad v.1 ^ 2 := by
    unfold shell Rad
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hShellI (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] :
      Integrable (fun a : (J → ℝ) × (SG × SE) => shell a.1 a.2) (μ.prod (Q.prod PE)) := by
    apply ((hRi2.comp_fst PE).comp_snd μ).mono' hShellM.aestronglyMeasurable
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (hShell0 _ _)]
    exact hShellLe _ _
  have hShellAvg (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
      (hc : ∀ (z : J → ℝ) (lo wid : ℝ), 0 < wid →
        μ.real {y | (⨆ j : J, y j + z j) ∈ Set.Icc lo (lo + wid)} ≤ C0 * kappa * wid) :
      (∫ y, ∫ v, shell y v ∂(Q.prod PE) ∂μ) ≤ C0 * kappa * Real.sqrt t * ((1 + Cr) * Real.sqrt L) := by
    have hCk : 0 ≤ C0 * kappa := by
      have hh := hc 0 0 1 zero_lt_one
      exact (ENNReal.toReal_nonneg.trans (by simpa only [mul_one] using hh))
    rw [integral_integral_swap (hShellI μ)]
    have hOne (v : SG × SE) : (∫ y, shell y v ∂μ) ≤ C0 * kappa * Real.sqrt t * Rad v.1 := by
      let D : Set (J → ℝ) := {y | 0 < top y v ∧ top y v ≤ Real.sqrt t / Rad v.1}
      have hmD : MeasurableSet D :=
        (measurableSet_lt measurable_const (hTopM.comp (measurable_id.prodMk measurable_const))).inter
          (measurableSet_le (hTopM.comp (measurable_id.prodMk measurable_const)) measurable_const)
      have hpos : 0 < Rad v.1 := zero_lt_one.trans_le (hRadiusOne (G v.1))
      have he : (fun y => shell y v) = D.indicator (fun _ => Rad v.1 ^ 2) := by
        funext y
        simp only [shell, D, Rad, Set.indicator, Set.mem_setOf_eq]
      rw [he, integral_indicator hmD, setIntegral_const, smul_eq_mul]
      have hS : μ.real D ≤ C0 * kappa * (Real.sqrt t / Rad v.1) := by
        refine (measureReal_mono (s₂ := {y | (⨆ j : J, y j + (B v.1 - A v.2) j) ∈
          Set.Icc 0 (0 + Real.sqrt t / Rad v.1)}) (fun y hy => ?_)).trans
          (hc _ 0 _ (div_pos (Real.sqrt_pos.2 ht0) hpos))
        have heq : (⨆ j : J, y j + (B v.1 - A v.2) j) = top y v := by
          simp only [top, Pi.sub_apply, add_sub_assoc]
        change 0 < top y v ∧ top y v ≤ Real.sqrt t / Rad v.1 at hy
        exact ⟨by rw [heq]; exact hy.1.le, by simpa only [heq, zero_add] using hy.2⟩
      calc
        μ.real D * Rad v.1 ^ 2 ≤ (C0 * kappa * (Real.sqrt t / Rad v.1)) * Rad v.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hS (sq_nonneg _)
        _ = _ := by field_simp
    calc
      _ ≤ ∫ v : SG × SE, C0 * kappa * Real.sqrt t * Rad v.1 ∂(Q.prod PE) :=
        integral_mono (hShellI μ).integral_prod_right ((hRi.comp_fst PE).const_mul _) hOne
      _ = C0 * kappa * Real.sqrt t * (∫ g, Rad g ∂Q) := by
        rw [integral_const_mul, integral_prod _ (hRi.comp_fst PE)]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hRadMean (mul_nonneg hCk (Real.sqrt_nonneg _))
  let Avg (y : J → ℝ) := ∫ g, Rad g * wsum (y + B g) ∂Q
  have hWSm : Measurable (fun a : (J → ℝ) × SG => wsum (a.1 + B a.2)) :=
    hWsumC.measurable.comp (measurable_fst.add (hBm.comp measurable_snd))
  have hWSi (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] :
      Integrable (fun a : (J → ℝ) × SG => wsum (a.1 + B a.2)) (μ.prod Q) := by
    apply Integrable.of_bound hWSm.aestronglyMeasurable ell⁻¹
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (hWsum0 _)]
    exact hWsumLe _
  have hAvgI (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] :
      Integrable (fun a : (J → ℝ) × SG => Rad a.2 * wsum (a.1 + B a.2)) (μ.prod Q) := by
    apply ((hRi.comp_snd μ).const_mul ell⁻¹).mono'
      ((hRadm.comp measurable_snd).mul hWSm).aestronglyMeasurable
    filter_upwards with a
    change ‖Rad a.2 * wsum (a.1 + B a.2)‖ ≤ ell⁻¹ * Rad a.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hRad0 _) (hWsum0 _)), mul_comm ell⁻¹]
    exact mul_le_mul_of_nonneg_left (hWsumLe _) (hRad0 _)
  have hWI (y : J → ℝ) (j : J) : Integrable (fun g => weight j (y + B g)) Q := by
    apply Integrable.of_bound ((hWeightC j).measurable.comp (measurable_const.add hBm)).aestronglyMeasurable ell⁻¹
    filter_upwards with g
    change ‖weight j (y + B g)‖ ≤ ell⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (hWeight0 _ _)]
    exact hWeightLe _ _
  have hqFormula (y : J → ℝ) : q y = ∫ g, wsum (y + B g) ∂Q := by
    rw [integral_finset_sum Finset.univ (fun j _ => hWI y j)]
    exact Finset.sum_congr rfl (fun j _ => (hFace y j).1)
  have hqAvg (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
      (hc : ∀ z : J → ℝ, (∫ y, wsum (y + z) ∂μ) ≤ C0 * kappa) :
      (∫ y, q y ∂μ) ≤ C0 * kappa := by
    simp only [hqFormula]
    rw [integral_integral_swap (hWSi μ)]
    calc
      _ ≤ ∫ _g : SG, C0 * kappa ∂Q :=
        integral_mono (hWSi μ).integral_prod_right (integrable_const _) (fun g => hc (B g))
      _ = _ := by simp
  have hAvgBound (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
      (hc : ∀ z : J → ℝ, (∫ y, wsum (y + z) ∂μ) ≤ C0 * kappa) :
      (∫ y, Avg y ∂μ) ≤ C0 * kappa * ((1 + Cr) * Real.sqrt L) := by
    have hCk : 0 ≤ C0 * kappa := (integral_nonneg (fun _ => hWsum0 _)).trans (hc 0)
    change (∫ y, ∫ g, Rad g * wsum (y + B g) ∂Q ∂μ) ≤ _
    rw [integral_integral_swap (hAvgI μ)]
    calc
      _ ≤ ∫ g, C0 * kappa * Rad g ∂Q := by
        apply integral_mono (hAvgI μ).integral_prod_right (hRi.const_mul _)
        intro g
        change (∫ y, Rad g * wsum (y + B g) ∂μ) ≤ C0 * kappa * Rad g
        rw [integral_const_mul, mul_comm (C0 * kappa)]
        exact mul_le_mul_of_nonneg_left (hc (B g)) (hRad0 g)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hRadMean hCk
  have hRidgeC (j k : J) : Continuous (ridge j k) :=
    (((hFaceC j).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).neg
  have hWC : Continuous W := by
    unfold W
    fun_prop (disch := exact hRidgeC _ _)
  have hW0 (y : J → ℝ) : 0 ≤ W y := by
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hOmegaHi j k)) (Real.sqrt_nonneg _))
      (hRidgeNonneg j k (ne_of_lt (Finset.mem_Ioi.mp hk)) y)
  have hWIntegrable (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] : Integrable W μ := by
    apply ((hShellI μ).integral_prod_left.const_mul (Cr / t)).mono' hWC.measurable.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
    exact hW y
  have hWAvg (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
      (hc : ∀ (z : J → ℝ) (lo wid : ℝ), 0 < wid →
        μ.real {y | (⨆ j : J, y j + z j) ∈ Set.Icc lo (lo + wid)} ≤ C0 * kappa * wid) :
      (∫ y, W y ∂μ) ≤ Cr * (1 + Cr) * (C0 * kappa) * Real.sqrt L / Real.sqrt t := by
    calc
      _ ≤ ∫ y, (Cr / t) * (∫ v, shell y v ∂(Q.prod PE)) ∂μ :=
        integral_mono (hWIntegrable μ) ((hShellI μ).integral_prod_left.const_mul _) (hW)
      _ ≤ (Cr / t) * (C0 * kappa * Real.sqrt t * ((1 + Cr) * Real.sqrt L)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hShellAvg μ hc) (div_nonneg hCr.le ht0.le)
      _ = _ := by
        have hst := Real.sqrt_pos.2 ht0
        have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        have hdiv : Real.sqrt t / t = (Real.sqrt t)⁻¹ := by
          apply (div_eq_iff ht0.ne').2
          calc
            Real.sqrt t = (Real.sqrt t)⁻¹ * Real.sqrt t ^ 2 := by field_simp [hst.ne']
            _ = _ := by rw [hs]
        calc
          _ = Cr * (1 + Cr) * (C0 * kappa) * Real.sqrt L * (Real.sqrt t / t) := by ring
          _ = _ := by rw [hdiv, div_eq_mul_inv]
  have hq0 (y : J → ℝ) : 0 ≤ q y := by
    rw [hqFormula]
    exact integral_nonneg (fun _ => hWsum0 _)
  have hqLe (y : J → ℝ) : q y ≤ ell⁻¹ := by
    rw [hqFormula]
    calc
      _ ≤ ∫ _g : SG, ell⁻¹ ∂Q := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => hWsum0 _) (integrable_const _)
        (Filter.Eventually.of_forall fun _ => hWsumLe _)
      _ = _ := by simp
  let rend (j k : J) (x : J → ℝ) := 2 * F x * pi j x * pi k x / ell ^ 2
  have hRend0 (j k : J) (x : J → ℝ) : 0 ≤ rend j k x := by
    dsimp only [rend]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hFpos x).le)
      (hPi0 j x)) (hPi0 k x)) (sq_nonneg _)
  have hRendC (j k : J) : Continuous (rend j k) := by
    unfold rend
    fun_prop (disch := first | exact hPiC _ | exact hFC)
  have hRendI (j k : J) (y : J → ℝ) : Integrable (fun g => rend j k (y + B g)) Q := by
    have hm : Measurable (fun g => rend j k (y + B g)) :=
      (hRendC j k).measurable.comp (measurable_const.add hBm)
    apply Integrable.of_bound hm.aestronglyMeasurable (2 / ell ^ 2)
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (hRend0 _ _ _)]
    dsimp only [rend]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      2 * F (y + B g) * pi j (y + B g) * pi k (y + B g) ≤ 2 * 1 * 1 * 1 := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hFle _) (by norm_num))
          (hPiLe _ _) (hPi0 _ _) (by norm_num)) (hPiLe _ _) (hPi0 _ _) (by norm_num)
      _ = _ := by ring
  have hRidgeSum (y : J → ℝ) : (∑ j : J, ∑ k ∈ Finset.Ioi j, ridge j k y) ≤ (2 / ell) * q y := by
    have hEach (j : J) : (∑ k ∈ Finset.Ioi j, ridge j k y) ≤ (2 / ell) * face j y := by
      calc
        _ = ∫ g, ∑ k ∈ Finset.Ioi j, rend j k (y + B g) ∂Q := by
          rw [integral_finset_sum _ (fun k _ => hRendI j k y)]
          exact Finset.sum_congr rfl (fun k hk => hMixed y j k (ne_of_lt (Finset.mem_Ioi.mp hk)))
        _ ≤ ∫ g, (2 / ell) * weight j (y + B g) ∂Q := by
          apply integral_mono (integrable_finset_sum _ (fun k _ => hRendI j k y)) ((hWI y j).const_mul _)
          intro g
          let x := y + B g
          change (∑ k ∈ Finset.Ioi j, rend j k x) ≤ (2 / ell) * weight j x
          have hh : (∑ k ∈ Finset.Ioi j, pi k x) ≤ 1 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hPi0 k x)).trans (hPiSum x)
          calc
            _ = (2 * F x * pi j x / ell ^ 2) * ∑ k ∈ Finset.Ioi j, pi k x := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun k _ => by unfold rend; ring)
            _ ≤ (2 * F x * pi j x / ell ^ 2) * 1 := mul_le_mul_of_nonneg_left hh
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hFpos x).le) (hPi0 _ _)) (sq_nonneg _))
            _ = _ := by unfold weight; field_simp
        _ = _ := by
          rw [integral_const_mul]
          exact congrArg ((2 / ell) * ·) (hFace y j).1.symm
    rw [show q y = ∑ j : J, face j y from rfl, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hEach j)
  have hStein (j : J) (y : J → ℝ) : Real.sqrt t * fderiv ℝ (face j) y (col j) =
      ∫ g, R.mulVec (G g) j * weight j (y + B g) ∂Q := (hFace y j).2
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hRadWI (y : J → ℝ) (j : J) : Integrable (fun g => Rad g * weight j (y + B g)) Q := by
    have hm : Measurable (fun g => Rad g * weight j (y + B g)) :=
      hRadm.mul ((hWeightC j).measurable.comp (measurable_const.add hBm))
    apply (hRi.const_mul ell⁻¹).mono' hm.aestronglyMeasurable
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hRad0 _) (hWeight0 _ _)), mul_comm ell⁻¹]
    exact mul_le_mul_of_nonneg_left (hWeightLe _ _) (hRad0 _)
  have hSteinAbs (j : J) (y : J → ℝ) : |fderiv ℝ (face j) y (col j)| ≤
      (Real.sqrt t)⁻¹ * (∫ g, Rad g * weight j (y + B g) ∂Q) := by
    have hh := norm_integral_le_integral_norm (μ := Q) (fun g => R.mulVec (G g) j * weight j (y + B g))
    simp only [Real.norm_eq_abs] at hh
    rw [← hStein j y, abs_mul, abs_of_pos hst] at hh
    have hi : (∫ g, |R.mulVec (G g) j * weight j (y + B g)| ∂Q) ≤
        ∫ g, Rad g * weight j (y + B g) ∂Q := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hRadWI y j)
      filter_upwards with g
      rw [abs_mul, abs_of_nonneg (hWeight0 _ _)]
      exact mul_le_mul_of_nonneg_right (by linarith [hRadius (G g) j]) (hWeight0 _ _)
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hst).2 (by rw [mul_comm]; exact hh.trans hi)
  let H (y : J → ℝ) := (3 / Real.sqrt L * (Real.sqrt t)⁻¹) * Avg y +
    (Real.sqrt L)⁻¹ * W y + (16 * delta / ell) * q y
  have hPoint (l : Fin 2) (s : S) (y : J → ℝ) : |fderiv ℝ q y (Mpart l s)| ≤ Z l s * H y := by
    let v := Mpart l s
    let z := Z l s
    have hz : 0 ≤ z := hZ0 l s
    have hSingle : |∑ j : J, v j * fderiv ℝ (face j) y (col j)| ≤
        z * ((3 / Real.sqrt L * (Real.sqrt t)⁻¹) * Avg y) := by
      calc
        _ ≤ ∑ j : J, |v j * fderiv ℝ (face j) y (col j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : J, (3 * z / Real.sqrt L) * ((Real.sqrt t)⁻¹ * ∫ g, Rad g * weight j (y + B g) ∂Q) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hCoordEnvelope l s j) (hSteinAbs j y) (abs_nonneg _)
            (div_nonneg (mul_nonneg (by norm_num) hz) hSqrtL.le)
        _ = _ := by
          have hAa : (∑ j : J, ∫ g, Rad g * weight j (y + B g) ∂Q) = Avg y := by
            rw [← integral_finset_sum Finset.univ (fun j _ => hRadWI y j)]
            apply integral_congr_ae
            filter_upwards with g
            exact (Finset.mul_sum _ _ _).symm
          simp only [← Finset.mul_sum, hAa]
          ring
    have hPairB : |∑ j : J, ∑ k ∈ Finset.Ioi j, (v j + v k) * (1 - Omega j k) * ridge j k y| ≤
        z * ((Real.sqrt L)⁻¹ * W y + (16 * delta / ell) * q y) := by
      let b (j k : J) := (1 - Omega j k) * Real.sqrt (1 + Omega j k) * ridge j k y
      have hi (j k : J) (hk : k ∈ Finset.Ioi j) : |(v j + v k) * (1 - Omega j k) * ridge j k y| ≤
          z * ((Real.sqrt L)⁻¹ * b j k + (8 * delta) * ridge j k y) := by
        have hr0 := hRidgeNonneg j k (ne_of_lt (Finset.mem_Ioi.mp hk)) y
        have hρ0 := sub_nonneg.2 (hOmegaHi j k)
        have hρ2 : 1 - Omega j k ≤ 2 := by linarith [hOmegaLo j k]
        rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hr0]
        calc
          _ ≤ (z * (Real.sqrt (1 + Omega j k) / Real.sqrt L + 4 * delta)) * (1 - Omega j k) * ridge j k y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPairEnvelope l s j k) hρ0) hr0
          _ = z * ((Real.sqrt L)⁻¹ * b j k + (4 * delta) * (1 - Omega j k) * ridge j k y) := by dsimp [b]; ring
          _ ≤ _ := by
            have hh : (4 * delta) * (1 - Omega j k) ≤ 8 * delta := by
              calc
                _ ≤ (4 * delta) * 2 := mul_le_mul_of_nonneg_left hρ2 (by positivity)
                _ = _ := by ring
            exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hh hr0) _) hz
      calc
        _ ≤ ∑ j : J, ∑ k ∈ Finset.Ioi j, |(v j + v k) * (1 - Omega j k) * ridge j k y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j : J, ∑ k ∈ Finset.Ioi j, z * ((Real.sqrt L)⁻¹ * b j k + (8 * delta) * ridge j k y) :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k hk => hi j k hk))
        _ = z * ((Real.sqrt L)⁻¹ * W y + (8 * delta) * ∑ j : J, ∑ k ∈ Finset.Ioi j, ridge j k y) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, W, b]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hRidgeSum y) (show 0 ≤ 8 * delta by positivity)
          apply mul_le_mul_of_nonneg_left _ hz
          apply add_le_add_right
          convert h using 1 <;> ring
    change |fderiv ℝ q y v| ≤ z * H y
    rw [hDrift]
    exact (abs_sub _ _).trans (by
      calc
        _ ≤ _ := add_le_add hSingle hPairB
        _ = _ := by dsimp only [H]; ring)
  have hSub (l : Fin 2) : Fsub l ≤ ms := by
    apply iSup_le
    intro i
    exact ((heta_meas i.val).prodMk (hmask_meas i.val)).comap_le
  have hJoint (l : Fin 2) :
      @Measure.compProd S (J → ℝ) (Fsub l) inferInstance (P.trim (hSub l)) (K l) =
      @Measure.map S (S × (J → ℝ)) ms (@MeasurableSpace.prod S (J → ℝ) (Fsub l) inferInstance)
        (fun s : S => (s, Y s)) P := by
    have hid : @Measurable S S ms (Fsub l) id := measurable_id.mono le_rfl (hSub l)
    have hgraph : @Measurable S (S × (J → ℝ)) ms
        (@MeasurableSpace.prod S (J → ℝ) (Fsub l) inferInstance) (fun s => (s, Y s)) :=
      hid.prodMk hY
    letI : MeasurableSpace S := Fsub l
    letI := hKprob l
    haveI : IsProbabilityMeasure (P.trim (hSub l)) := ⟨by rw [trim_measurableSet_eq _ MeasurableSet.univ]; simp⟩
    apply Measure.ext_prod
    intro D A' hD hA'
    rw [Measure.compProd_apply_prod hD hA', Measure.map_apply hgraph (hD.prod hA')]
    rw [← lintegral_indicator hD, lintegral_trim (hSub l) (((K l).measurable_coe hA').indicator hD),
      lintegral_indicator ((hSub l) D hD)]
    exact hKlaw l A' D hA' hD
  have hqm : Measurable q := by
    unfold q
    exact (continuous_finset_sum _ (fun j _ => (hFaceC j).continuous)).measurable
  have hAvgm : Measurable Avg := by
    have hm : Measurable (fun a : (J → ℝ) × SG => Rad a.2 * wsum (a.1 + B a.2)) :=
      (hRadm.comp measurable_snd).mul hWSm
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hAvg0 (y : J → ℝ) : 0 ≤ Avg y := integral_nonneg (fun _ => mul_nonneg (hRad0 _) (hWsum0 _))
  let cA := 3 / Real.sqrt L * (Real.sqrt t)⁻¹
  let cW := (Real.sqrt L)⁻¹
  let cq := 16 * delta / ell
  have hca : 0 ≤ cA := mul_nonneg (div_nonneg (by norm_num) hSqrtL.le) (inv_nonneg.2 hst.le)
  have hcw : 0 ≤ cW := inv_nonneg.2 hSqrtL.le
  have hcq : 0 ≤ cq := div_nonneg (mul_nonneg (by norm_num) hdelta.le) hell.le
  have hH0 (y : J → ℝ) : 0 ≤ H y :=
    add_nonneg (add_nonneg (mul_nonneg hca (hAvg0 y)) (mul_nonneg hcw (hW0 y))) (mul_nonneg hcq (hq0 y))
  have hHm : Measurable H :=
    ((measurable_const.mul hAvgm).add (measurable_const.mul hWC.measurable)).add (measurable_const.mul hqm)
  have hHi (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] : Integrable H μ := by
    have hqi : Integrable q μ := by
      apply Integrable.of_bound hqm.aestronglyMeasurable ell⁻¹
      exact Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 y)]; exact hqLe y)
    exact (((hAvgI μ).integral_prod_left.const_mul cA).add ((hWIntegrable μ).const_mul cW)).add (hqi.const_mul cq)
  let Dbound := 32 * (1 + Cr) ^ 2 * (C0 * kappa) * ((Real.sqrt t)⁻¹ + delta / ell)
  have hHBound (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
      (hc : ∀ (z : J → ℝ) (lo wid : ℝ), 0 < wid →
        μ.real {y | (⨆ j : J, y j + z j) ∈ Set.Icc lo (lo + wid)} ≤ C0 * kappa * wid)
      (hw : ∀ z : J → ℝ, (∫ y, wsum (y + z) ∂μ) ≤ C0 * kappa) :
      (∫ y, H y ∂μ) ≤ Dbound := by
    have hCk : 0 ≤ C0 * kappa := (integral_nonneg (fun _ => hWsum0 _)).trans (hw 0)
    have hqi : Integrable q μ := by
      rw [show q = (fun y => ∫ g, wsum (y + B g) ∂Q) from funext hqFormula]
      exact (hWSi μ).integral_prod_left
    have hai : Integrable Avg μ := (hAvgI μ).integral_prod_left
    have hwi := hWIntegrable μ
    change (∫ y, cA * Avg y + cW * W y + cq * q y ∂μ) ≤ _
    have hiAW : Integrable (fun y => cA * Avg y + cW * W y) μ :=
      (hai.const_mul cA).add (hwi.const_mul cW)
    rw [integral_add hiAW (hqi.const_mul cq), integral_add (hai.const_mul cA) (hwi.const_mul cW)]
    simp only [integral_const_mul]
    calc
      _ ≤ cA * (C0 * kappa * ((1 + Cr) * Real.sqrt L)) +
          cW * (Cr * (1 + Cr) * (C0 * kappa) * Real.sqrt L / Real.sqrt t) + cq * (C0 * kappa) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hAvgBound μ hw) hca)
          (mul_le_mul_of_nonneg_left (hWAvg μ hc) hcw)) (mul_le_mul_of_nonneg_left (hqAvg μ hw) hcq)
      _ = (C0 * kappa) * ((1 + Cr) * (3 + Cr) * (Real.sqrt t)⁻¹ + 16 * (delta / ell)) := by
        dsimp only [cA, cW, cq]
        field_simp [hSqrtL.ne', hst.ne', hell.ne'] <;> ring
      _ ≤ _ := by
        have h1 : (1 + Cr) * (3 + Cr) ≤ 32 * (1 + Cr) ^ 2 := by nlinarith [sq_nonneg Cr]
        have h2 : 16 ≤ 32 * (1 + Cr) ^ 2 := by nlinarith [sq_nonneg Cr]
        calc
          _ ≤ (C0 * kappa) * ((32 * (1 + Cr) ^ 2) * (Real.sqrt t)⁻¹ +
              (32 * (1 + Cr) ^ 2) * (delta / ell)) := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hst.le))
              (mul_le_mul_of_nonneg_right h2 (div_nonneg hdelta.le hell.le))) hCk
          _ = _ := by dsimp only [Dbound]; ring
  have hLawP (l : Fin 2) (s : S) : IsProbabilityMeasure (law l s) := by
    letI := hKprob l
    change IsProbabilityMeasure (K l s)
    infer_instance
  have hDH (l : Fin 2) : ∀ᵐ s ∂P, (∫ y, H y ∂law l s) ≤ Dbound := by
    filter_upwards [hconditional] with s hs
    letI := hLawP l s
    exact hHBound (law l s) (hs l).1 (hs l).2
  have hTransfer (l : Fin 2) :
      (∫⁻ s, ENNReal.ofReal (Z l s * H (Y s)) ∂P) ≤ ∫⁻ s, ENNReal.ofReal (Z l s * Dbound) ∂P := by
    have hid : @Measurable S S ms (Fsub l) id := measurable_id.mono le_rfl (hSub l)
    have hgraph : @Measurable S (S × (J → ℝ)) ms
        (@MeasurableSpace.prod S (J → ℝ) (Fsub l) inferInstance) (fun s => (s, Y s)) := hid.prodMk hY
    letI : MeasurableSpace S := Fsub l
    letI := hKprob l
    haveI : IsProbabilityMeasure (P.trim (hSub l)) := ⟨by rw [trim_measurableSet_eq _ MeasurableSet.univ]; simp⟩
    let f (v : S × (J → ℝ)) := ENNReal.ofReal (Z l v.1 * H v.2)
    have hfm : Measurable f := (((hZm l).comp measurable_fst).mul (hHm.comp measurable_snd)).ennreal_ofReal
    have hmInner : Measurable (fun s => ∫⁻ y, f (s,y) ∂law l s) :=
      Measurable.lintegral_kernel_prod_right (κ := K l) (f := fun s y => f (s,y)) hfm
    calc
      _ = ∫⁻ a, f a ∂(@Measure.map S (S × (J → ℝ)) ms inferInstance (fun s => (s, Y s)) P) :=
        (@lintegral_map S (S × (J → ℝ)) ms inferInstance P f (fun s => (s, Y s)) hfm hgraph).symm
      _ = ∫⁻ a, f a ∂(Measure.compProd (P.trim (hSub l)) (K l)) := by rw [hJoint l]
      _ = ∫⁻ s, ∫⁻ y, f (s,y) ∂law l s ∂(P.trim (hSub l)) := Measure.lintegral_compProd hfm
      _ = @lintegral S ms P (fun s => ∫⁻ y, f (s,y) ∂law l s) := lintegral_trim (hSub l) hmInner
      _ ≤ _ := by
        apply @lintegral_mono_ae S ms P
        filter_upwards [hDH l] with s hs
        letI := hLawP l s
        have hi : Integrable (fun y => Z l s * H y) (law l s) := (hHi _).const_mul _
        have he := ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun y => mul_nonneg (hZ0 l s) (hH0 y))
        change (∫⁻ y, ENNReal.ofReal (Z l s * H y) ∂law l s) ≤ ENNReal.ofReal (Z l s * Dbound)
        rw [← he, integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs (hZ0 l s))
  obtain ⟨s₀, hs₀⟩ := hconditional.exists
  have hCk : 0 ≤ C0 * kappa := (integral_nonneg (fun _ => hWsum0 _)).trans ((hs₀ 0).2 0)
  have hTime : 0 ≤ (Real.sqrt t)⁻¹ + delta / ell :=
    add_nonneg (inv_nonneg.2 hst.le) (div_nonneg hdelta.le hell.le)
  have hD0 : 0 ≤ Dbound :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCk) hTime
  have hZmAmb (l : Fin 2) : Measurable (Z l) := (hZm l).mono (hSub l) le_rfl
  let ZH (l : Fin 2) (s : S) := Z l s * H (Y s)
  have hZH0 (l : Fin 2) (s : S) : 0 ≤ ZH l s := mul_nonneg (hZ0 l s) (hH0 _)
  have hZHi (l : Fin 2) : Integrable (ZH l) P := by
    have hm : Measurable (ZH l) := (hZmAmb l).mul (hHm.comp hY)
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (hZH0 l))).2 ?_⟩
    have he := ofReal_integral_eq_lintegral_ofReal ((hZi l).const_mul Dbound)
      (Filter.Eventually.of_forall fun s => mul_nonneg hD0 (hZ0 l s))
    refine (hTransfer l).trans_lt ?_
    rw [show (∫⁻ s, ENNReal.ofReal (Z l s * Dbound) ∂P) =
        ∫⁻ s, ENNReal.ofReal (Dbound * Z l s) ∂P by simp only [mul_comm Dbound], ← he]
    exact ENNReal.ofReal_lt_top
  have hZHE (l : Fin 2) : (∫ s, ZH l s ∂P) ≤ Dbound * (7 * L) := by
    have he1 := ofReal_integral_eq_lintegral_ofReal (hZHi l) (Filter.Eventually.of_forall (hZH0 l))
    have he2 := ofReal_integral_eq_lintegral_ofReal ((hZi l).const_mul Dbound)
      (Filter.Eventually.of_forall fun s => mul_nonneg hD0 (hZ0 l s))
    have htE := hTransfer l
    change (∫⁻ s, ENNReal.ofReal (ZH l s) ∂P) ≤ _ at htE
    rw [← he1] at htE
    simp only [mul_comm (Z l _) Dbound, ← he2, integral_const_mul] at htE
    have hR0 : 0 ≤ Dbound * (∫ s, Z l s ∂P) := mul_nonneg hD0 (integral_nonneg (hZ0 l))
    have hg : (∫ s, ZH l s ∂P) ≤ Dbound * (∫ s, Z l s ∂P) :=
      (ENNReal.ofReal_le_ofReal_iff hR0).mp htE
    exact hg.trans (mul_le_mul_of_nonneg_left (hZE l) hD0)
  have hFinalPt (s : S) : |fderiv ℝ q (Y s) (M s)| ≤ ZH 0 s + ZH 1 s := by
    change |fderiv ℝ q (Y s) (Mpart 0 s + Mpart 1 s)| ≤ _
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hPoint 0 s (Y s)) (hPoint 1 s (Y s)))
  calc
    _ ≤ ∫ s, ZH 0 s + ZH 1 s ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((hZHi 0).add (hZHi 1)) (Filter.Eventually.of_forall hFinalPt)
    _ ≤ Dbound * (7 * L) + Dbound * (7 * L) := by
      rw [integral_add (hZHi 0) (hZHi 1)]
      exact add_le_add (hZHE 0) (hZHE 1)
    _ = 448 * (1 + Cr) ^ 2 * (C0 * kappa) * L * ((Real.sqrt t)⁻¹ + delta / ell) := by
      dsimp only [Dbound]
      ring
    _ ≤ _ := by
      have hh : 0 ≤ (1 + Cr) ^ 2 * (C0 * kappa) * L * ((Real.sqrt t)⁻¹ + delta / ell) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCk) hL0.le) hTime
      nlinarith only [hh]
  /- @proof-region region.target-node.session.e7be8509dd1411cd end -/

end Statlib.Imported

