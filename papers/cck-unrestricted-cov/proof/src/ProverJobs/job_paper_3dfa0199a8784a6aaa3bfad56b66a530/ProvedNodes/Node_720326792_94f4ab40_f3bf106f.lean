import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1325763312_e46c0c32_70c8b716
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_192290477_0410ce61_f37f500e
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2632589163_d7d8145d_2614b349
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3343104226_6c158dbb_7a570bea
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_363811148_72a32f21_6cd87080
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_730262857_92c58953_5790dbd0

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxHeartbeats 4000000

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
theorem centered_mask_comparisons_94f4ab40 : ∀ {S : Type*} [MeasurableSpace S] (mu : Measure S) [IsProbabilityMeasure mu]
    (n m r : ℕ) (R : Matrix (Fin m) (Fin r) ℝ)
    (hR : ∀ j : Fin m, (∑ k : Fin r, R j k ^ (2 : ℕ)) = 1)
    (eta : Fin n → S → Fin m → ℝ) (delta : ℝ)
    (hmeas : ∀ i : Fin n, Measurable (eta i)) (hindep : iIndepFun eta mu)
    (hcenter : ∀ i : Fin n, (∫ omega : S, eta i omega ∂mu) = 0)
    (hbound : ∀ i : Fin n, ∀ᵐ omega : S ∂mu, ‖eta i omega‖ ≤ delta)
    (hcov : ∀ j k : Fin m,
      (∑ i : Fin n, (∫ omega : S, eta i omega j * eta i omega k ∂mu)) =
        (R * R.transpose) j k)
    (ell : ℝ) (hell : 0 < ell) (hwidth : 6 * delta ≤ ell / 10000)
    (b c : ℝ) (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ (1 : ℝ) / 2)
    (tau beta lam : ℝ) (htau : 0 < tau) (hbeta : 0 < beta)
    (hlam : lam = -(ell / 1024) ∨ lam = ell / 1024)
    (d : Fin m → ℝ) (B : ℝ) (hB : 0 < B),
    let E : Type := Fin m → ℝ
    let Mat : Type := Matrix (Fin m) (Fin m) ℝ
    let nu : Measure ℝ := (ENNReal.ofReal B)⁻¹ • (volume.restrict (Set.Icc (0 : ℝ) B))
    let a : ℝ → ℝ := fun t => 1 + t
    let rho : ℝ → ℝ := fun t => (1 - t) / (a t) ^ (2 : ℕ)
    let M : ℝ → Finset (Fin n) → S → E := fun t J omega =>
      a t • (∑ i ∈ J, eta i omega)
    let X : ℝ → Finset (Fin n) → S → ℝ → E := fun t J omega z =>
      M t J omega - d - z • (fun _ : Fin m => (1 : ℝ))
    let L : ℝ → (E → E → ℝ) → ℝ := fun t f =>
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i : Fin n, if i ∈ J then rho t else 1 - rho t) *
          (∫ pair : S × ℝ, f (M t J pair.1) (X t J pair.1 pair.2) ∂(mu.prod nu))
    let dot : E → E → ℝ := fun v w => ∑ j : Fin m, v j * w j
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let Omega : Mat := R * R.transpose
    let T (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] E :=
      LinearMap.toContinuousLinearMap
        ((Matrix.mulVecLin (Real.sqrt (max t 0) • R)).comp
          (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)
    let F (x : E) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let U (t : ℝ) (x : E) : ℝ := -(∫ g : EuclideanSpace ℝ (Fin r), F (x + T t g) ∂gamma)
    let basisVec (j : Fin m) : E := Pi.single j (1 : ℝ)
    let p (t : ℝ) (x : E) (j : Fin m) : ℝ := fderiv ℝ (U t) x (basisVec j)
    let H (t : ℝ) (x : E) : Mat :=
      fun j k => iteratedFDeriv ℝ 2 (U t) x ![basisVec j, basisVec k]
    let P (t : ℝ) (x : E) : Mat := Matrix.diagonal (p t x)
    let q (t : ℝ) (x : E) : ℝ := ∑ j : Fin m, p t x j
    let D2q (t : ℝ) (x : E) : Mat :=
      fun j k => iteratedFDeriv ℝ 2 (q t) x ![basisVec j, basisVec k]
    let gradq (t : ℝ) (x : E) : E := fun j => fderiv ℝ (q t) x (basisVec j)
    let Ip (t : ℝ) (x : E) : Mat := H t x * (P t x)⁻¹ * H t x
    let K (t : ℝ) (x : E) : Mat := (2 : ℝ) • Ip t x - D2q t x
    let Idm : Mat := 1
    let Ptau (t : ℝ) (x : E) : Mat := P t x + tau • Idm
    let Itau (t : ℝ) (x : E) : Mat := H t x * (Ptau t x)⁻¹ * H t x
    let Phi (v : E) : ℝ :=
      ∑ j : Fin m, (∫ s in (0 : ℝ)..v j, Real.log (beta * (s + tau)))
    let correction (t : ℝ) (y : E) : E := fun j => lam * Real.log (beta * (p t y j + tau))
    ∃ Y : ℝ → E → E,
      let u (t : ℝ) (x : E) : ℝ :=
        let y := Y t x
        U t y + (∑ j : Fin m, p t y j * (x j - y j)) + lam * Phi (p t y)
      let Flam (t : ℝ) : ℝ := L t (fun _ x => u t x)
      let kt (t : ℝ) : ℝ := L t (fun _ x => Matrix.trace (Omega * K t (Y t x)))
      let it (t : ℝ) : ℝ := L t (fun _ x => Matrix.trace (Omega * Itau t (Y t x)))
      let et (t : ℝ) : ℝ := L t (fun _ x =>
        Matrix.trace (Omega * (Ip t (Y t x) - Itau t (Y t x))))
      let drift (t : ℝ) : ℝ := L t (fun v x => dot v (gradq t (Y t x)))
      (∀ t : ℝ, t ∈ Set.Icc b c → ∀ x y : E,
        y = Y t x ↔ y = x + correction t y) ∧
      ContinuousOn Flam (Set.Icc b c) ∧
      ContDiffOn ℝ 1 Flam (Set.Ioo b c) ∧
      (∀ t : ℝ, t ∈ Set.Ioo b c →
        Real.sign lam * deriv Flam t ≤ -(|lam| / 4) * it t + 576 * delta * kt t ∧
        kt t ≤ 4 * (it t + et t + |drift t|)) := by
  /- @proof-region region.target-node.session.56e3caf464ec15b8 begin -/
  classical
  intro S _ mu _ n m r R hrows eta delta hmeas hindep hcenter hbounded hcov
    ell hell hwidth b c hb hbc hc tau beta lam htau hbeta hlam d B hB
  intro E Mat shiftLaw a ret M X pathMean dot gamma Omega T F U e p H P q Dq2 gradQ Ip K Idm
    Ptau Itau Phi correction
  have hlamabs : |lam| = ell / 1024 := by
    rcases hlam with h | h
    · rw [h, abs_neg, abs_of_pos (by positivity : 0 < ell / 1024)]
    · rw [h, abs_of_pos (by positivity : 0 < ell / 1024)]
  have htime : ∀ t ∈ Set.Ioo b c, 0 < t ∧ 1 / 2 ≤ 1 - t := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hret : ∀ t ∈ Set.Icc b c, 0 ≤ ret t ∧ ret t ≤ 1 ∧
      (1 + t)^2 * ret t = 1 - t := by
    intro t ht
    have ht0 : 0 ≤ t := hb.trans ht.1
    have ht1 : t ≤ 1 / 2 := ht.2.trans hc
    have hs : 0 < (1 + t)^2 := by positivity
    change 0 ≤ (1 - t) / (1 + t)^2 ∧ (1 - t) / (1 + t)^2 ≤ 1 ∧
      (1 + t)^2 * ((1 - t) / (1 + t)^2) = 1 - t
    refine ⟨div_nonneg (by linarith) hs.le, (div_le_iff₀ hs).2 ?_, ?_⟩
    · nlinarith [sq_nonneg t]
    · field_simp
  have hlam0 : lam ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hlamabs
    linarith
  letI : IsFiniteMeasure shiftLaw := ⟨by
    change (((ENNReal.ofReal B)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc 0 B))
      Set.univ < ⊤
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero]
    change (ENNReal.ofReal B)⁻¹ * ENNReal.ofReal B < ⊤
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (by positivity)))
      (by simp)⟩
  have hsupport : shiftLaw (Set.Icc (0 : ℝ) B)ᶜ = 0 := by
    change (((ENNReal.ofReal B)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc 0 B))
      (Set.Icc (0 : ℝ) B)ᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]
    simp
  have hC : (∑ i : Fin n, (fun j k : Fin m => ∫ ω : S, eta i ω j * eta i ω k ∂mu) :
      Matrix (Fin m) (Fin m) ℝ) = Omega := by
    ext j k
    rw [Matrix.sum_apply]
    exact hcov j k
  by_cases hm : 1 ≤ m
  swap
  · have hm0 : m = 0 := by omega
    subst m
    refine ⟨fun _ x => x, ?_⟩
    intro u Flambda kt it et drift
    refine ⟨?_, ?_⟩
    · intro t ht x y
      have hy : y = x := by funext j; exact Fin.elim0 j
      have hz : y = x + correction t y := by funext j; exact Fin.elim0 j
      exact ⟨fun _ => hz, fun _ => hy⟩
    have hu0 : ∀ t x, u t x = -(∫ _ : EuclideanSpace ℝ (Fin r), (1 : ℝ) ∂gamma) := by
      intro t x
      simp [u, U, F, Phi]
    have hsum (t : ℝ) : (∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i : Fin n, if i ∈ J then ret t else 1 - ret t) = 1 := by
      have he := Finset.prod_add (fun _ : Fin n => ret t) (fun _ => 1 - ret t) Finset.univ
      simp only [add_sub_cancel, Finset.prod_const_one] at he
      refine Eq.trans (Finset.sum_congr rfl ?_) he.symm
      intro J _
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
      simp
    have hFl : Flambda = fun _ : ℝ => ∫ _ : S × ℝ,
        -(∫ _ : EuclideanSpace ℝ (Fin r), (1 : ℝ) ∂gamma) ∂(mu.prod shiftLaw) := by
      funext t
      change (∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i : Fin n, if i ∈ J then ret t else 1 - ret t) *
          (∫ z : S × ℝ, u t (X t J z.1 z.2) ∂(mu.prod shiftLaw))) = _
      simp only [hu0, ← Finset.sum_mul, hsum, one_mul]
    have hk : ∀ t, kt t = 0 := by simp [kt, pathMean, Matrix.trace]
    have hi : ∀ t, it t = 0 := by simp [it, pathMean, Matrix.trace]
    have he : ∀ t, et t = 0 := by simp [et, pathMean, Matrix.trace]
    have hd : ∀ t, drift t = 0 := by simp [drift, pathMean, dot]
    rw [hFl]
    exact ⟨continuousOn_const, contDiffOn_const, fun t _ => by
      simp [hk, hi, he, hd, deriv_const]⟩
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    let j : Fin m := ⟨0, by omega⟩
    have hj := hcov j j
    rw [Matrix.mul_apply] at hj
    simp only [Matrix.transpose_apply, ← pow_two, hrows] at hj
    subst n
    simp at hj
  have hr : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    obtain ⟨j⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hj := hrows j
    subst r
    simp at hj
  have hdelta : 0 ≤ delta := by
    by_contra! hd
    let i : Fin n := ⟨0, by omega⟩
    have hempty : {ω : S | ¬ ‖eta i ω‖ ≤ delta} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      linarith [norm_nonneg (eta i ω)]
    have he := ae_iff.mp (hbounded i)
    rw [hempty] at he
    simp at he
  have hmask (t : ℝ) (ht : t ∈ Set.Ioo b c) :=
    finite_mask_replacement_calculus_0410ce61 mu n m eta delta hdelta hmeas hindep
      hcenter hbounded d B hB shiftLaw hsupport t (htime t ht).1 (ht.2.trans_le hc)
  obtain ⟨Y, hYc, hYtop, hYspa, hYheat⟩ := entropy_displacement_6c158dbb
    m r hm hr ell hell R hrows b c hb hbc hc tau beta lam htau hbeta hlamabs.le
  refine ⟨Y, ?_⟩
  intro u Flambda kt it et drift
  refine ⟨?_, ?_⟩
  · intro t ht x y
    have hy := (hYspa t ht).2 x
    exact ⟨fun h => h.symm ▸ hy.1, hy.2.1 y⟩
  let quad := fun (A : Mat) (v : E) => dot v (A.mulVec v)
  let Du2 : ℝ → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
    fun t x j k => iteratedFDeriv ℝ 2 (u t) x ![e j, e k]
  let DP := fun (t : ℝ) (y : Fin m → ℝ) =>
    Matrix.trace (Omega * H t y * (Ptau t y - lam • H t y)⁻¹ * H t y)
  have hloc (t : ℝ) (ht : t ∈ Set.Icc b c) (x x' v : Fin m → ℝ)
      (hx : ‖x' - x‖ ≤ 4 * delta) :
      |quad (Du2 t x' - Du2 t x) v| ≤ 144 * delta * quad (K t (Y t x)) v :=
    ((hYspa t ht).2 x).2.2.2.2.2.2.2.2 delta hdelta hwidth x' v hx
  have hheat (t : ℝ) (ht : t ∈ Set.Ioo b c) (x : Fin m → ℝ) :
      deriv (fun s => u s x) t - Matrix.trace (Omega * Du2 t x) / 2 =
        -(lam / 2) * DP t (Y t x) := by
    have hh : HasDerivAt (fun s => u s x)
        ((1 / 2 : ℝ) * Matrix.trace (Omega * Du2 t x) - (lam / 2) * DP t (Y t x)) t :=
      hYheat t ht x
    rw [hh.deriv]
    ring
  have hDP (t : ℝ) (ht : t ∈ Set.Icc b c) (x : Fin m → ℝ) :
      Matrix.trace (Omega * Itau t (Y t x)) / 2 ≤ DP t (Y t x) :=
    calc
      _ = (1 / 2 : ℝ) * Matrix.trace (Omega * Itau t (Y t x)) := by ring
      _ ≤ _ := ((hYspa t ht).2 x).2.2.2.2.2.1.1
  have hDu2 (t : ℝ) (x : Fin m → ℝ) (j k : Fin m) :
      Du2 t x j k = fderiv ℝ (fderiv ℝ (u t)) x (e j) (e k) := by
    unfold Du2
    rw [iteratedFDeriv_two_apply]
    rfl
  have hweighted (t : ℝ) (x : Fin m → ℝ) :=
    weighted_face_curvature_e46c0c32 m r hm hr ell hell (T t) x
  have hKnonneg (t : ℝ) (x v : Fin m → ℝ) : 0 ≤ quad (K t x) v :=
    ((hweighted t x).2.2.1 v).1.trans ((hweighted t x).2.2.1 v).2.1
  let gPi : Measure (Fin r → ℝ) := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
  let U0 : ℝ × E → ℝ := fun z =>
    -(∫ g : Fin r → ℝ, F (z.2 + Real.sqrt z.1 • R.mulVec g) ∂gPi)
  have hU0 (t : ℝ) (x : E) : U t x = U0 (t, x) := by
    unfold U U0 gamma
    rw [integral_map_equiv]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with g
    have hT : T t ((MeasurableEquiv.toLp 2 (Fin r → ℝ)) g) =
        (Real.sqrt (max t 0) • R).mulVec g := rfl
    rw [hT, Matrix.smul_mulVec]
    congr 3
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  have he (j : Fin m) : e j = fun k => if k = j then 1 else 0 := by
    funext k
    by_cases h : k = j
    · subst k; simp [e]
    · simp [e, Pi.single, h]
  have hp0 (t : ℝ) (x : E) (j : Fin m) : p t x j =
      fderiv ℝ (fun y : E => U0 (t, y)) x (fun k => if k = j then 1 else 0) := by
    have hEq : U t = fun y : E => U0 (t, y) := funext (hU0 t)
    change fderiv ℝ (U t) x (e j) = _
    rw [hEq, he]
  have hreg := logistic_gaussian_joint_regularity_92c58953 m r hm hr
    (Matrix.mulVecLin R) ell hell
  have hUc : ContinuousOn (fun z : ℝ × E => U z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) := by
    have hEq : (fun z : ℝ × E => U z.1 z.2) = U0 := by
      funext z; exact hU0 z.1 z.2
    rw [hEq]
    exact hreg.2.1
  have hUd : ContDiffOn ℝ 3 (fun z : ℝ × E => U z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) := by
    have hEq : (fun z : ℝ × E => U z.1 z.2) = U0 := by
      funext z; exact hU0 z.1 z.2
    rw [hEq]
    exact hreg.2.2.2.1
  let p0 : ℝ × E → E := fun z j =>
    fderiv ℝ (fun y : E => U0 (z.1, y)) z.2 (fun k => if k = j then 1 else 0)
  have hpEq : (fun z : ℝ × E => p z.1 z.2) = p0 := by
    funext z j
    exact hp0 z.1 z.2 j
  have hpc : ContinuousOn (fun z : ℝ × E => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) := by
    rw [hpEq]
    exact hreg.2.2.1
  have hpd : ContDiffOn ℝ 2 (fun z : ℝ × E => p z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [hpEq]
    exact hreg.2.2.2.2.1
  let Cslab : Set (ℝ × E) := Set.Icc b c ×ˢ Set.univ
  let Oslab : Set (ℝ × E) := Set.Ioo b c ×ˢ Set.univ
  have hOopen : IsOpen Oslab := isOpen_Ioo.prod isOpen_univ
  have hOsub : Oslab ⊆ Cslab := fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩
  let Z : ℝ × E → ℝ × E := fun z => (z.1, Y z.1 z.2)
  have hZc : ContinuousOn Z Cslab := continuous_fst.continuousOn.prodMk hYc
  have htwoTop : (2 : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) := by
    change ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
    exact WithTop.coe_mono le_top
  have hYd : ContDiffOn ℝ 2 (fun z : ℝ × E => Y z.1 z.2) Oslab := by
    exact hYtop.of_le htwoTop
  have hZd : ContDiffOn ℝ 2 Z Oslab := contDiffOn_fst.prodMk hYd
  have hZnonneg : Set.MapsTo Z Cslab (Set.Ici 0 ×ˢ Set.univ) :=
    fun z hz => ⟨hb.trans hz.1.1, Set.mem_univ _⟩
  have hZpos : Set.MapsTo Z Oslab (Set.Ioi 0 ×ˢ Set.univ) :=
    fun z hz => ⟨hb.trans_lt hz.1.1, Set.mem_univ _⟩
  have hpcY : ContinuousOn (fun z : ℝ × E => p z.1 (Y z.1 z.2)) Cslab :=
    hpc.comp hZc hZnonneg
  have hpdY : ContDiffOn ℝ 2 (fun z : ℝ × E => p z.1 (Y z.1 z.2)) Oslab :=
    hpd.comp hZd hZpos
  have hUcY : ContinuousOn (fun z : ℝ × E => U z.1 (Y z.1 z.2)) Cslab :=
    (fun (g : ℝ × E → ℝ) (hg : ContinuousOn g (Set.Ici 0 ×ˢ Set.univ)) =>
      hg.comp hZc hZnonneg) (fun z => U z.1 z.2) hUc
  have h23 : (2 : WithTop ENat) ≤ 3 := by
    change ((2 : ENat) : WithTop ENat) ≤ ((3 : ENat) : WithTop ENat)
    apply WithTop.coe_mono
    change ((2 : ℕ) : ENat) ≤ ((3 : ℕ) : ENat)
    exact WithTop.coe_mono (by decide : (2 : ℕ) ≤ 3)
  have hUdY : ContDiffOn ℝ 2 (fun z : ℝ × E => U z.1 (Y z.1 z.2)) Oslab :=
    (fun (g : ℝ × E → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioi 0 ×ˢ Set.univ)) =>
      hg.comp hZd hZpos) (fun z => U z.1 z.2) (hUd.of_le h23)
  have hppos (t : ℝ) (y : E) (j : Fin m) : 0 < p t y j := ((hweighted t y).1 j).2
  let primitive : ℝ → ℝ := fun v => ∫ s in (0 : ℝ)..v, Real.log (beta * (s + tau))
  have hprim : ContDiffOn ℝ 2 primitive (Set.Ioi 0) := by
    as_aux_lemma =>
      have hlog : ContDiffOn ℝ 1 (fun s : ℝ => Real.log (beta * (s + tau))) (Set.Ioi 0) := by
        apply ContDiffOn.log
        · fun_prop
        · intro s hs
          have hs' : 0 < s := hs
          positivity
      have hder (v : ℝ) (hv : 0 < v) : HasDerivAt primitive (Real.log (beta * (v + tau))) v := by
        apply intervalIntegral.integral_hasDerivAt_right
        · apply ContinuousOn.intervalIntegrable
          intro s hs
          rw [Set.uIcc_of_le hv.le] at hs
          have hpos : 0 < beta * (s + tau) := mul_pos hbeta (add_pos_of_nonneg_of_pos hs.1 htau)
          have ha : Continuous (fun w : ℝ => beta * (w + tau)) := by fun_prop
          have hslog : ContinuousAt (fun w : ℝ => Real.log (beta * (w + tau))) s :=
            ContinuousAt.comp (f := fun w : ℝ => beta * (w + tau))
              (g := Real.log) (Real.continuousAt_log hpos.ne') ha.continuousAt
          exact hslog.continuousWithinAt
        · have ha : Measurable (fun w : ℝ => beta * (w + tau)) := by fun_prop
          exact (Real.measurable_log.comp ha).stronglyMeasurable.stronglyMeasurableAtFilter
        · have ha : Continuous (fun w : ℝ => beta * (w + tau)) := by fun_prop
          have hh : beta * (v + tau) ≠ 0 := by positivity
          exact ContinuousAt.comp (f := fun w : ℝ => beta * (w + tau))
            (g := Real.log) (Real.continuousAt_log hh) ha.continuousAt
      apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) (f₂ := primitive) (s₂ := Set.Ioi 0) isOpen_Ioi).2
      refine ⟨fun v hv => (hder v hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hlog.congr (fun v hv => (hder v hv).deriv)
  have huC : ContinuousOn (fun z : ℝ × E => u z.1 z.2) Cslab := by
    change ContinuousOn (fun z : ℝ × E => U z.1 (Y z.1 z.2) +
      (∑ j : Fin m, p z.1 (Y z.1 z.2) j * (z.2 j - Y z.1 z.2 j)) +
      lam * (∑ j : Fin m, primitive (p z.1 (Y z.1 z.2) j))) Cslab
    have hlin : ContinuousOn (fun z : ℝ × E => ∑ j : Fin m,
        p z.1 (Y z.1 z.2) j * (z.2 j - Y z.1 z.2 j)) Cslab := by
      apply continuousOn_finset_sum Finset.univ
      intro j _
      have hj : ContinuousOn (fun z : ℝ × E => p z.1 (Y z.1 z.2) j) Cslab :=
        (continuous_apply j).comp_continuousOn hpcY
      have hyj : ContinuousOn (fun z : ℝ × E => Y z.1 z.2 j) Cslab :=
        (continuous_apply j).comp_continuousOn hYc
      exact hj.mul (((continuous_apply j).comp continuous_snd).continuousOn.sub hyj)
    have hent : ContinuousOn (fun z : ℝ × E => ∑ j : Fin m,
        primitive (p z.1 (Y z.1 z.2) j)) Cslab := by
      apply continuousOn_finset_sum Finset.univ
      intro j _
      have hj : ContinuousOn (fun z : ℝ × E => p z.1 (Y z.1 z.2) j) Cslab :=
        (continuous_apply j).comp_continuousOn hpcY
      exact hprim.continuousOn.comp hj (fun z _ => hppos z.1 (Y z.1 z.2) j)
    exact (hUcY.add hlin).add (continuousOn_const.mul hent)
  have huD : ContDiffOn ℝ 2 (fun z : ℝ × E => u z.1 z.2) Oslab := by
    change ContDiffOn ℝ 2 (fun z : ℝ × E => U z.1 (Y z.1 z.2) +
      (∑ j : Fin m, p z.1 (Y z.1 z.2) j * (z.2 j - Y z.1 z.2 j)) +
      lam * (∑ j : Fin m, primitive (p z.1 (Y z.1 z.2) j))) Oslab
    have hpj (j : Fin m) : ContDiffOn ℝ 2 (fun z : ℝ × E => p z.1 (Y z.1 z.2) j) Oslab :=
      (contDiffOn_pi.mp hpdY) j
    have hYj (j : Fin m) : ContDiffOn ℝ 2 (fun z : ℝ × E => Y z.1 z.2 j) Oslab :=
      (contDiffOn_pi.mp hYd) j
    have hsj (j : Fin m) : ContDiffOn ℝ 2 (fun z : ℝ × E => z.2 j) Oslab := by
      have hs : ContDiffOn ℝ 2 (Prod.snd : ℝ × E → E) Oslab := contDiffOn_snd
      exact (contDiffOn_pi.mp hs) j
    have hlin : ContDiffOn ℝ 2 (fun z : ℝ × E => ∑ j : Fin m,
        p z.1 (Y z.1 z.2) j * (z.2 j - Y z.1 z.2 j)) Oslab := by
      apply ContDiffOn.sum
      intro j _
      exact (hpj j).mul ((hsj j).sub (hYj j))
    have hent : ContDiffOn ℝ 2 (fun z : ℝ × E => ∑ j : Fin m,
        primitive (p z.1 (Y z.1 z.2) j)) Oslab := by
      apply ContDiffOn.sum
      intro j _
      exact hprim.comp (hpj j) (fun z _ => hppos z.1 (Y z.1 z.2) j)
    exact (hUdY.add hlin).add (contDiffOn_const.mul hent)
  let slice : ℝ → E → ℝ × E := fun t x => (t, x)
  have hslice (t : ℝ) : ContDiff ℝ 2 (slice t) := by
    change ContDiff ℝ 2 (fun x : E => (t, x))
    fun_prop
  have hsp (t : ℝ) (ht : t ∈ Set.Ioo b c) : ContDiff ℝ 2 (u t) := by
    have hmap : ∀ x : E, slice t x ∈ Oslab := fun x => ⟨ht, Set.mem_univ x⟩
    have hh : ContDiff ℝ 2 ((fun z : ℝ × E => u z.1 z.2) ∘ slice t) :=
      ContDiffOn.comp_contDiff (g := fun z : ℝ × E => u z.1 z.2) (f := slice t)
        (s := Oslab) huD (hslice t) hmap
    exact hh
  have hqs (t : ℝ) (ht : t ∈ Set.Ioo b c) : ContDiff ℝ 2 (q t) := by
    have hmap : ∀ x : E, slice t x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      fun x => ⟨(htime t ht).1, Set.mem_univ x⟩
    have hpS' : ContDiff ℝ 2 ((fun z : ℝ × E => p z.1 z.2) ∘ slice t) :=
      ContDiffOn.comp_contDiff (g := fun z : ℝ × E => p z.1 z.2) (f := slice t)
        hpd (hslice t) hmap
    have hpS : ContDiff ℝ 2 (p t) := hpS'
    change ContDiff ℝ 2 (fun x : E => ∑ j : Fin m, p t x j)
    apply ContDiff.sum
    intro j _
    exact (contDiff_pi.mp hpS) j
  have hV (t : ℝ) (ht : t ∈ Set.Ioo b c) :
      ContDiff ℝ 1 (fun x : E => gradQ t (Y t x)) := by
    have hmap : ∀ x : E, slice t x ∈ Oslab := fun x => ⟨ht, Set.mem_univ x⟩
    have hYt' : ContDiff ℝ 2 ((fun z : ℝ × E => Y z.1 z.2) ∘ slice t) :=
      ContDiffOn.comp_contDiff (g := fun z : ℝ × E => Y z.1 z.2) (f := slice t)
        (s := Oslab) hYd (hslice t) hmap
    have hYt : ContDiff ℝ 2 (Y t) := hYt'
    have hone : (1 : WithTop ENat) ≤ 2 := by
      change ((1 : ENat) : WithTop ENat) ≤ ((2 : ENat) : WithTop ENat)
      apply WithTop.coe_mono
      change ((1 : ℕ) : ENat) ≤ ((2 : ℕ) : ENat)
      exact WithTop.coe_mono (by decide : (1 : ℕ) ≤ 2)
    have hft : ContDiff ℝ 1 (fderiv ℝ (q t)) := (hqs t ht).fderiv_right (m := 1) le_rfl
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ 1 (fun x : E => fderiv ℝ (q t) (Y t x) (e j))
    have hj : ContDiff ℝ 1 (fun x : E => fderiv ℝ (q t) x (e j)) :=
      hft.clm_apply (contDiff_const : ContDiff ℝ 1 (fun _ : E => e j))
    exact hj.comp (hYt.of_le hone)
  have hHC (t : ℝ) (ht : t ∈ Set.Ioo b c) : Continuous (H t) := by
    have hmap (x : E) : slice t x ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) :=
      ⟨(htime t ht).1, Set.mem_univ x⟩
    have huS : ContDiff ℝ 2 (U t) :=
      ContDiffOn.comp_contDiff (g := fun z : ℝ × E => U z.1 z.2) (f := slice t)
        (hUd.of_le h23) (hslice t) hmap
    have hh := huS.continuous_iteratedFDeriv (m := 2) le_rfl
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    exact (ContinuousMultilinearMap.uniformContinuous_eval_const ![e j, e k]).continuous.comp hh
  have hDqC (t : ℝ) (ht : t ∈ Set.Ioo b c) : Continuous (Dq2 t) := by
    have hh := (hqs t ht).continuous_iteratedFDeriv (m := 2) le_rfl
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    exact (ContinuousMultilinearMap.uniformContinuous_eval_const ![e j, e k]).continuous.comp hh
  have hICs (t : ℝ) (ht : t ∈ Set.Ioo b c) : Continuous (Ip t) ∧ Continuous (Itau t) := by
    have hmap : Set.MapsTo (slice t) Set.univ (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      fun x _ => ⟨(htime t ht).1.le, Set.mem_univ x⟩
    have hpC' : ContinuousOn ((fun z : ℝ × E => p z.1 z.2) ∘ slice t) Set.univ :=
      ContinuousOn.comp (g := fun z : ℝ × E => p z.1 z.2) (f := slice t) hpc
        (hslice t).continuous.continuousOn hmap
    have hpC : Continuous (p t) := continuousOn_univ.mp hpC'
    have hinv (g : E → E) (hg : Continuous g) (hgn : ∀ x j, g x j ≠ 0) :
        Continuous (fun x => (Matrix.diagonal (g x))⁻¹) := by
      have heq : (fun x => (Matrix.diagonal (g x))⁻¹) =
          (fun x => Matrix.diagonal (fun j => (g x j)⁻¹)) := by
        funext x
        rw [Matrix.inv_diagonal]
        congr 1
        funext j
        have hu : IsUnit (g x) := Pi.isUnit_iff.mpr (fun k => (hgn x k).isUnit)
        have hh := congrFun (Ring.mul_inverse_cancel (g x) hu) j
        change g x j * Ring.inverse (g x) j = 1 at hh
        calc
          Ring.inverse (g x) j = (g x j)⁻¹ * (g x j * Ring.inverse (g x) j) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hgn x j), one_mul]
          _ = (g x j)⁻¹ := by rw [hh, mul_one]
      rw [heq]
      exact Continuous.matrix_diagonal (continuous_pi fun j =>
        ((continuous_apply j).comp hg).inv₀ (fun x => hgn x j))
    have hpinv : Continuous (fun x => (P t x)⁻¹) :=
      hinv (p t) hpC (fun x j => (hppos t x j).ne')
    have htinv : Continuous (fun x => (Ptau t x)⁻¹) := by
      let g : E → E := fun x j => p t x j + tau
      have hg : Continuous g := continuous_pi fun j => ((continuous_apply j).comp hpC).add continuous_const
      have heq (x : E) : Ptau t x = Matrix.diagonal (g x) := by
        change Matrix.diagonal (p t x) + tau • (1 : Mat) = _
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        congr 1
        funext j
        change p t x j + tau * 1 = p t x j + tau
        rw [mul_one]
      simpa only [heq] using hinv g hg (fun x j => (add_pos (hppos t x j) htau).ne')
    exact ⟨((hHC t ht).matrix_mul hpinv).matrix_mul (hHC t ht),
      ((hHC t ht).matrix_mul htinv).matrix_mul (hHC t ht)⟩
  have hIpC (t : ℝ) (ht : t ∈ Set.Ioo b c) : Continuous (Ip t) := (hICs t ht).1
  have hKC (t : ℝ) (ht : t ∈ Set.Ioo b c) : Continuous (K t) :=
    (continuous_const.smul (hIpC t ht)).sub (hDqC t ht)
  have hYC (t : ℝ) (ht : t ∈ Set.Icc b c) : Continuous (Y t) := by
    have hm' : Set.MapsTo (slice t) Set.univ Cslab := fun x _ => ⟨ht, Set.mem_univ x⟩
    have hh : ContinuousOn ((fun z : ℝ × E => Y z.1 z.2) ∘ slice t) Set.univ :=
      ContinuousOn.comp (g := fun z : ℝ × E => Y z.1 z.2) (f := slice t)
        hYc (hslice t).continuous.continuousOn hm'
    exact continuousOn_univ.mp hh
  let Cov : Mat := ∑ i : Fin n, (fun j k : Fin m => ∫ ω : S, eta i ω j * eta i ω k ∂mu)
  have hCov : Cov = Omega := hC
  have hmaskDer (t : ℝ) (ht : t ∈ Set.Ioo b c) :
      |deriv Flambda t - pathMean t (fun _ x => -(lam / 2) * DP t (Y t x))| ≤
        576 * delta * kt t := by
    let Q : E → Mat := fun x => K t (Y t x)
    have htc : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
    have hQC : Continuous Q := (hKC t ht).comp (hYC t htc)
    have h12 : (1 : WithTop ENat) ≤ 2 := by
      change ((1 : ENat) : WithTop ENat) ≤ ((2 : ENat) : WithTop ENat)
      apply WithTop.coe_mono
      change ((1 : ℕ) : ENat) ≤ ((2 : ℕ) : ENat)
      exact WithTop.coe_mono (by decide : (1 : ℕ) ≤ 2)
    have hU : ∃ A : Set ℝ, IsOpen A ∧ t ∈ A ∧
        ContDiffOn ℝ 1 (fun z : ℝ × E => u z.1 z.2) {z | z.1 ∈ A} := by
      refine ⟨Set.Ioo b c, isOpen_Ioo, ht, ?_⟩
      exact (huD.of_le h12).mono (fun z hz => ⟨hz, Set.mem_univ _⟩)
    let HF : E → Matrix (Fin m) (Fin m) ℝ :=
      fun x j k => fderiv ℝ (fderiv ℝ (u t)) x (e j) (e k)
    have hmat (x : E) : HF x = Du2 t x := by
      ext j k
      exact (hDu2 t x j k).symm
    have hloc' (x x' v : E) (hx : ‖x' - x‖ ≤ 4 * delta) :
        |quad (HF x' - HF x) v| ≤
          144 * delta * quad (Q x) v := by
      rw [hmat, hmat]
      exact hloc t htc x x' v hx
    obtain ⟨f', hf', hbd⟩ := (hmask t ht).1 u Q hU (hsp t ht) hQC hloc'
    have hfd : HasDerivAt Flambda f' t := hf'
    change |f' - pathMean t (fun _ x => deriv (fun s => u s x) t -
      Matrix.trace (Cov * HF x) / 2)| ≤
        576 * delta * pathMean t (fun _ x => Matrix.trace (Cov * Q x)) at hbd
    rw [hCov] at hbd
    simp only [hmat, hheat t ht] at hbd
    rw [hfd.deriv]
    exact hbd
  have hYclose (t : ℝ) (ht : t ∈ Set.Icc b c) (x x' : E)
      (hx : ‖x' - x‖ ≤ 4 * delta) : ‖Y t x' - Y t x‖ ≤ ell / 10000 := by
    have hLip := (hYspa t ht).1.dist_le_mul (Y t x') (Y t x)
    have hL : ‖correction t (Y t x') - correction t (Y t x)‖ ≤
        (1 / 3 : ℝ) * ‖Y t x' - Y t x‖ := by
      rw [dist_eq_norm, dist_eq_norm] at hLip
      exact_mod_cast hLip
    have hEq : Y t x' - Y t x = (x' - x) +
        (correction t (Y t x') - correction t (Y t x)) := by
      nth_rw 1 [((hYspa t ht).2 x').1, ((hYspa t ht).2 x).1]
      abel
    have htri : ‖Y t x' - Y t x‖ ≤ ‖x' - x‖ +
        ‖correction t (Y t x') - correction t (Y t x)‖ := by
      rw [hEq]
      exact norm_add_le _ _
    linarith
  have hqsum2 (t : ℝ) (ht : t ∈ Set.Ioo b c) (x v w : E) :
      iteratedFDeriv ℝ 2 (q t) x ![v, w] =
        ∑ j : Fin m, iteratedFDeriv ℝ 2 (fun y => p t y j) x ![v, w] := by
    have hmap : ∀ x : E, slice t x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      fun x => ⟨(htime t ht).1, Set.mem_univ x⟩
    have hpS' : ContDiff ℝ 2 ((fun z : ℝ × E => p z.1 z.2) ∘ slice t) :=
      ContDiffOn.comp_contDiff (g := fun z : ℝ × E => p z.1 z.2) (f := slice t)
        hpd (hslice t) hmap
    have hpS : ContDiff ℝ 2 (p t) := hpS'
    have hsum : iteratedFDeriv ℝ 2 (q t) =
        ∑ j : Fin m, iteratedFDeriv ℝ 2 (fun y => p t y j) :=
      iteratedFDeriv_sum (fun j _ => (contDiff_pi.mp hpS) j)
    rw [hsum, Finset.sum_apply]
    simp
  have hqmix (t : ℝ) (ht : t ∈ Set.Ioo b c) (x v w : E) :
      |iteratedFDeriv ℝ 2 (q t) x ![v, w]| ≤
        Real.sqrt (quad (K t x) v * quad (K t x) w) := by
    rw [hqsum2 t ht]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((hweighted t x).2.2.2.1 v w)
  have hregPath : ContinuousOn Flambda (Set.Icc b c) ∧ ContDiffOn ℝ 1 Flambda (Set.Ioo b c) := by
    have h12 : (1 : WithTop ENat) ≤ 2 := by
      change ((1 : ENat) : WithTop ENat) ≤ ((2 : ENat) : WithTop ENat)
      apply WithTop.coe_mono
      change ((1 : ℕ) : ENat) ≤ ((2 : ℕ) : ENat)
      exact WithTop.coe_mono (by decide : (1 : ℕ) ≤ 2)
    have hpath := bounded_mask_path_regularity_72a32f21 mu n m eta delta hdelta hmeas hbounded
      d B hB shiftLaw hsupport b c hb hbc hc
    exact hpath.1 (fun z : ℝ × (Fin m → ℝ) => u z.1 z.2) huC (huD.of_le h12)
  let JY : ℝ → E → Mat := fun t x =>
    (Idm - lam • ((Ptau t (Y t x))⁻¹ * H t (Y t x)))⁻¹
  have hDupper (t : ℝ) (ht : t ∈ Set.Ioo b c) (x x' v : E)
      (hx : ‖x' - x‖ ≤ 4 * delta) :
      dot v (fderiv ℝ (fun z : E => gradQ t (Y t z)) x' v) ≤
        quad ((2 : ℝ) • Ip t (Y t x) - (1 / 2 : ℝ) • K t (Y t x)) v := by
    have htc : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
    have hYf (z : E) : HasFDerivAt (Y t)
        ((Matrix.mulVecLin (JY t z)).toContinuousLinearMap) z :=
      ((hYspa t htc).2 z).2.2.2.1
    have hJ (z : E) (j k : Fin m) : JY t z j k = fderiv ℝ (Y t) z (e k) j := by
      rw [(hYf z).fderiv]
      change JY t z j k = ((JY t z).mulVec (e k)) j
      simp only [Matrix.mulVec, dotProduct, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hD (z : E) (j k : Fin m) : Dq2 t z j k =
        fderiv ℝ (fderiv ℝ (q t)) z (e j) (e k) := by
      unfold Dq2
      rw [iteratedFDeriv_two_apply]
      rfl
    let D₂ : E → Mat := fun z j k => fderiv ℝ (fderiv ℝ (q t)) z (e j) (e k)
    have hDE (z : E) : Dq2 t z = D₂ z := by
      funext j k
      exact hD z j k
    have hKeq (z : E) : K t z = (2 : ℝ) • Ip t z - D₂ z := by
      change (2 : ℝ) • Ip t z - Dq2 t z = _
      rw [hDE]
    have hmix (z v w : E) : |fderiv ℝ (fderiv ℝ (q t)) z v w| ≤
        Real.sqrt (quad (K t z) v * quad (K t z) w) := by
      have hh := hqmix t ht z v w
      rw [iteratedFDeriv_two_apply] at hh
      exact hh
    have hnear (y z v : E) (hz : ‖z‖ ≤ ell / 10000) :
        quad (K t (y + z)) v ≤ 2 * quad (K t y) v ∧
        |quad (Dq2 t (y + z) - Dq2 t y) v| ≤ quad (K t y) v / 4 :=
      (hweighted t y).2.2.2.2.1 z hz v
    exact displaced_score_local_drift_bound_d7d8145d m (q t) (Ip t) (K t) (Y t) (JY t)
      delta (ell / 10000) (hqs t ht) (fun z => (hYf z).differentiableAt) hJ hKeq
      (hKnonneg t) (fun z => ((hYspa t htc).2 z).2.2.2.2.2.2.2.1) hmix
      (hYclose t htc) (fun y z v hz => (hnear y z v hz).1)
      (fun y z v hz => by
        change |quad (D₂ (y + z) - D₂ y) v| ≤ quad (K t y) v / 4
        rw [← hDE, ← hDE]
        exact (hnear y z v hz).2) x x' v hx
  have hmaskDr (t : ℝ) (ht : t ∈ Set.Ioo b c) :
      drift t ≤ (1 - t) * pathMean t (fun _ x =>
        Matrix.trace (Omega * ((2 : ℝ) • Ip t (Y t x) - (1 / 2 : ℝ) • K t (Y t x)))) := by
    let V : E → E := fun x => gradQ t (Y t x)
    let D : E → Mat := fun x => (2 : ℝ) • Ip t (Y t x) - (1 / 2 : ℝ) • K t (Y t x)
    have htc : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
    have hy : Continuous (Y t) := hYC t htc
    have hIC : Continuous (fun x => Ip t (Y t x)) := (hIpC t ht).comp hy
    have hKC' : Continuous (fun x => K t (Y t x)) := (hKC t ht).comp hy
    have hDC : Continuous D := (continuous_const.smul hIC).sub (continuous_const.smul hKC')
    have hlocV : ∀ x x' v : E, ‖x' - x‖ ≤ 4 * delta →
        dot v (fderiv ℝ V x' v) ≤ quad (D x) v := hDupper t ht
    have hh := (hmask t ht).2 V D (hV t ht) hDC hlocV
    change drift t ≤ (1 - t) * pathMean t (fun _ x => Matrix.trace (Cov * D x)) at hh
    rw [hCov] at hh
    exact hh
  clear_value u DP
  clear hweighted hmask hYspa hYheat
  have hUnscale (s : ℝ) (g : E → ℝ) (hs : s ≠ 0)
      (hg : Continuous (fun x => s * g x)) : Continuous g := by as_aux_lemma =>
    have heq : (fun x => s⁻¹ * (s * g x)) = g := by
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    rw [← heq]
    exact continuous_const.mul hg
  have hTimeC (w : ℝ × E → ℝ) (hw : ContDiffOn ℝ 2 w Oslab)
      (t : ℝ) (ht : t ∈ Set.Ioo b c) :
      Continuous (fun x : E => deriv (fun s => w (s, x)) t) := by as_aux_lemma =>
    clear * - hw hOopen ht hslice
    let dir : ℝ × E := (1, 0)
    have hd : ContDiffOn ℝ 1 (fderiv ℝ w) Oslab :=
      ContDiffOn.fderiv_of_isOpen (m := 1) (n := 2) hw hOopen le_rfl
    have hmap (x : E) : slice t x ∈ Oslab := ⟨ht, Set.mem_univ x⟩
    have hdC : Continuous (fun x : E => fderiv ℝ w (slice t x)) :=
      ContinuousOn.comp_continuous (g := fderiv ℝ w) (f := slice t)
        hd.continuousOn (hslice t).continuous hmap
    have htimeEq (x : E) : deriv (fun s => w (s, x)) t = fderiv ℝ w (slice t x) dir := by
      have hdw : DifferentiableAt ℝ w (slice t x) :=
        ((hw.differentiableOn (by norm_num : (2 : WithTop ENat) ≠ 0)) _ (hmap x)).differentiableAt
          (hOopen.mem_nhds (hmap x))
      have hs : HasDerivAt (fun s : ℝ => (s, x)) dir t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (hdw.hasFDerivAt.comp_hasDerivAt t hs).deriv
    simp only [htimeEq]
    exact hdC.clm_apply continuous_const
  have hHeatC (t : ℝ) (ht : t ∈ Set.Ioo b c) :
      Continuous (fun x : E => -(lam / 2) * DP t (Y t x)) := by
    have htC : Continuous (fun x : E => deriv (fun s => u s x) t) :=
      hTimeC (fun z => u z.1 z.2) huD t ht
    have hduC : Continuous (Du2 t) := by
      have hd2 := (hsp t ht).continuous_iteratedFDeriv (m := 2) le_rfl
      apply continuous_pi
      intro j
      apply continuous_pi
      intro k
      exact (ContinuousMultilinearMap.uniformContinuous_eval_const ![e j, e k]).continuous.comp hd2
    have hTrC : Continuous (fun x : E => Matrix.trace (Omega * Du2 t x)) :=
      (continuous_const.matrix_mul hduC).matrix_trace
    let f : E → ℝ := fun x => deriv (fun s => u s x) t
    let g : E → ℝ := fun x => Matrix.trace (Omega * Du2 t x)
    have hcombine (f g k : E → ℝ) (hf : Continuous f) (hg : Continuous g)
        (hk : (fun x => f x - g x / 2) = k) : Continuous k := by as_aux_lemma =>
      rw [← hk]
      exact hf.sub (hg.div_const 2)
    exact hcombine f g _ htC hTrC (funext (hheat t ht))
  refine ⟨hregPath.1, hregPath.2, ?_⟩
  intro t ht
  have htc : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
  let avg : (E → ℝ) → ℝ := fun g => pathMean t (fun _ x => g x)
  let wt : Finset (Fin n) → ℝ := fun J => ∏ i : Fin n, if i ∈ J then ret t else 1 - ret t
  have hwt (J : Finset (Fin n)) : 0 ≤ wt J := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact (hret t htc).1
    · exact sub_nonneg.mpr (hret t htc).2.1
  have hInt (g : E → ℝ) (hg : Continuous g) (J : Finset (Fin n)) :
      Integrable (fun z : S × ℝ => g (X t J z.1 z.2)) (mu.prod shiftLaw) :=
    (bounded_mask_path_regularity_72a32f21 mu n m eta delta hdelta hmeas hbounded
      d B hB shiftLaw hsupport b c hb hbc hc).2 t htc J g hg
  have hmono (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ x, f x ≤ g x) : avg f ≤ avg g := by as_aux_lemma =>
    unfold avg pathMean
    apply Finset.sum_le_sum
    intro J _
    exact mul_le_mul_of_nonneg_left (integral_mono (hInt f hf J) (hInt g hg J)
      (fun z => hfg (X t J z.1 z.2))) (hwt J)
  have hscale (s : ℝ) (g : E → ℝ) : avg (fun x => s * g x) = s * avg g := by as_aux_lemma =>
    unfold avg pathMean
    simp only [integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    ring
  have hsub (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g) :
      avg (fun x => f x - g x) = avg f - avg g := by as_aux_lemma =>
    unfold avg pathMean
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro J _
    rw [integral_sub (hInt f hf J) (hInt g hg J), mul_sub]
  let ti : E → ℝ := fun x => Matrix.trace (Omega * Itau t (Y t x))
  let tp : E → ℝ := fun x => Matrix.trace (Omega * Ip t (Y t x))
  let tk : E → ℝ := fun x => Matrix.trace (Omega * K t (Y t x))
  let df : E → ℝ := fun x => DP t (Y t x)
  have hy := hYC t htc
  have hti : Continuous ti := (continuous_const.matrix_mul ((hICs t ht).2.comp hy)).matrix_trace
  have htp : Continuous tp := (continuous_const.matrix_mul ((hIpC t ht).comp hy)).matrix_trace
  have htk : Continuous tk := (continuous_const.matrix_mul ((hKC t ht).comp hy)).matrix_trace
  have hdf : Continuous df := by
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have hz : -(lam / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hlam0 htwo)
    exact hUnscale _ df hz (hHeatC t ht)
  constructor
  · have hlow : (1 / 2 : ℝ) * it t ≤ avg df := by
      have hh (x : E) : (1 / 2 : ℝ) * ti x ≤ df x := by
        have hx := hDP t htc x
        change ti x / 2 ≤ df x at hx
        linarith only [hx]
      have hm := hmono (fun x => (1 / 2 : ℝ) * ti x) df (continuous_const.mul hti) hdf hh
      rw [hscale] at hm
      exact hm
    have herr : |deriv Flambda t - (-(lam / 2)) * avg df| ≤ 576 * delta * kt t := by
      have hh := hmaskDer t ht
      change |deriv Flambda t - avg (fun x => -(lam / 2) * df x)| ≤ _ at hh
      rwa [hscale] at hh
    have habs : 0 ≤ |lam| / 2 := div_nonneg (abs_nonneg _) (by norm_num)
    have hdip := mul_le_mul_of_nonneg_left hlow habs
    rcases lt_or_gt_of_ne hlam0 with hl | hl
    · rw [Real.sign_of_neg hl, abs_of_neg hl]
      rw [abs_of_neg hl] at hdip
      have he := neg_le_of_abs_le herr
      linarith only [hdip, he]
    · rw [Real.sign_of_pos hl, abs_of_pos hl]
      rw [abs_of_pos hl] at hdip
      have he := (le_abs_self _).trans herr
      linarith only [hdip, he]
  · have hEt : et t = avg tp - avg ti := by
      have heq (x : E) : Matrix.trace (Omega * (Ip t (Y t x) - Itau t (Y t x))) = tp x - ti x := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
      unfold et
      simp only [heq]
      exact hsub tp ti htp hti
    have hDr : drift t ≤ (1 - t) * (2 * (it t + et t) - kt t / 2) := by
      have heq (x : E) : Matrix.trace (Omega * ((2 : ℝ) • Ip t (Y t x) -
          (1 / 2 : ℝ) • K t (Y t x))) = 2 * tp x - (1 / 2 : ℝ) * tk x := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul]
        rfl
      have hh := hmaskDr t ht
      simp only [heq] at hh
      change drift t ≤ (1 - t) * avg (fun x => 2 * tp x - (1 / 2 : ℝ) * tk x) at hh
      rw [hsub _ _ (continuous_const.mul htp) (continuous_const.mul htk), hscale, hscale] at hh
      have htp' : avg tp = it t + et t := by
        have hi : avg ti = it t := rfl
        linarith only [hEt, hi]
      have htk' : avg tk = kt t := rfl
      rw [htp', htk'] at hh
      have hs (k : ℝ) : (1 / 2 : ℝ) * k = k / 2 := by ring
      rwa [hs] at hh
    have ht' : (1 / 2 : ℝ) ≤ 1 - t := (htime t ht).2
    have ht0 : 0 < 1 - t := by linarith only [ht']
    have hdiv : drift t / (1 - t) ≤ 2 * (it t + et t) - kt t / 2 :=
      (div_le_iff₀ ht0).2 (by rw [mul_comm]; exact hDr)
    have hneg : -drift t ≤ (2 * |drift t|) * (1 - t) := by
      calc
        -drift t ≤ |drift t| := neg_le_abs _
        _ = (2 * |drift t|) * (1 / 2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht' (mul_nonneg (by norm_num) (abs_nonneg _))
    have hdiv' := (div_le_iff₀ ht0).2 hneg
    rw [neg_div] at hdiv'
    linarith only [hdiv, hdiv']
  /- @proof-region region.target-node.session.56e3caf464ec15b8 end -/

end Statlib.Imported

