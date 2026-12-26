import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_offcritical_coercivity_5f95d537 : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p) (X : LassoDesign n p)
    (c1 a : ℝ) (hc1 : 0 < c1) (ha : 0 < a)
    (hKernel : ∀ v : LassoVec p, Matrix.mulVec X v = 0 →
      lassoL2Norm v ^ 2 ≤ c1 * (∑ j : Fin p, |v j|) ^ 2 / (p : ℝ))
    (hSpectral : ∀ t : ℝ, 0 < t →
      (∃ v : LassoVec p, v ≠ 0 ∧ Matrix.mulVec (X.transpose * X) v = t • v) →
        a ≤ t),
    ∀ b : LassoVec p,
      lassoL2Norm b ^ 2 ≤
        (2 * c1 / (p : ℝ)) * (∑ j : Fin p, |b j|) ^ 2 +
          ((1 + 2 * c1) / a) * lassoL2Norm (Matrix.mulVec X b) ^ 2 := by
  /- @proof-region region.target-node.session.d77f76f33d673b27 begin -/
  classical
  intro n p hn hp X c1 a hc1 ha hKernel hSpectral b
  have hsq {d : ℕ} (v : LassoVec d) : lassoL2Norm v ^ 2 = ∑ j, v j ^ 2 := by
    unfold lassoL2Norm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let G := X.transpose * X
  have hG : G.IsHermitian := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self X
  have hgram (u v : LassoVec p) :
      dotProduct u (G.mulVec v) = dotProduct (X.mulVec u) (X.mulVec v) := by
    change dotProduct u ((X.transpose * X).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have henergy (v : LassoVec p) : dotProduct v (G.mulVec v) = lassoL2Norm (X.mulVec v) ^ 2 := by
    rw [hgram, hsq]
    simp only [dotProduct, pow_two]
  have hsplit : ∃ k r : LassoVec p, b = k + r ∧ X.mulVec k = 0 ∧
      lassoL2Norm b ^ 2 = lassoL2Norm k ^ 2 + lassoL2Norm r ^ 2 ∧
      a * lassoL2Norm r ^ 2 ≤ lassoL2Norm (X.mulVec b) ^ 2 := by
    let E := EuclideanSpace ℝ (Fin p)
    let e := hG.eigenvectorBasis
    let ev := hG.eigenvalues
    let T (v : LassoVec p) : E := WithLp.toLp 2 v
    let C (v : LassoVec p) : LassoVec p := (e.repr (T v)).ofLp
    have hT (v : LassoVec p) : (T v).ofLp = v := WithLp.ofLp_toLp 2 v
    have hI (u v : E) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
      rw [PiLp.inner_apply]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply]
      change v.ofLp i * u.ofLp i = u.ofLp i * v.ofLp i
      exact mul_comm _ _
    have hCinj : Function.Injective C := by
      intro u v huv
      have h := congrArg (WithLp.toLp 2) huv
      change WithLp.toLp 2 (e.repr (T u)).ofLp = WithLp.toLp 2 (e.repr (T v)).ofLp at h
      simp only [WithLp.toLp_ofLp] at h
      exact congrArg WithLp.ofLp (e.repr.injective h)
    have hCv (v : LassoVec p) (i : Fin p) : C v i = inner ℝ (e i) (T v) :=
      e.repr_apply_apply (T v) i
    have hdiag (v : LassoVec p) (i : Fin p) : C (G.mulVec v) i = ev i * C v i := by
      have he : G.mulVec (e i).ofLp = ev i • (e i).ofLp := hG.mulVec_eigenvectorBasis i
      rw [hCv, hI, hT, hgram, dotProduct_comm (X.mulVec (e i).ofLp), ← hgram, he,
        dotProduct_smul, hCv, hI, hT, dotProduct_comm v]
      rfl
    have hd (u v : LassoVec p) : dotProduct (C u) (C v) = dotProduct u v := by
      simpa only [C, hI, hT] using e.repr.inner_map_map (T u) (T v)
    have hnorm (v : LassoVec p) : lassoL2Norm v ^ 2 = ∑ i, (C v i) ^ 2 := by
      rw [hsq]
      simpa only [dotProduct, pow_two] using (hd v v).symm
    have heval (i : Fin p) (hi : ev i ≠ 0) : a ≤ ev i := by
      have hpsd : G.PosSemidef := by
        simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self X
      have hnonneg : 0 ≤ ev i := hpsd.eigenvalues_nonneg i
      apply hSpectral (ev i) (lt_of_le_of_ne hnonneg (Ne.symm hi))
      refine ⟨(e i).ofLp, ?_, hG.mulVec_eigenvectorBasis i⟩
      intro h0
      apply e.orthonormal.ne_zero i
      simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) h0
    let kC : LassoVec p := fun i => if ev i = 0 then C b i else 0
    let rC : LassoVec p := fun i => if ev i = 0 then 0 else C b i
    let k : LassoVec p := (e.repr.symm (T kC)).ofLp
    let r : LassoVec p := (e.repr.symm (T rC)).ofLp
    have hkc : C k = kC := by
      simp only [C, k, T, WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    have hrc : C r = rC := by
      simp only [C, r, T, WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    have hbr : b = k + r := by
      apply hCinj
      change C b = (e.repr (WithLp.toLp 2 (k + r))).ofLp
      rw [WithLp.toLp_add, map_add, WithLp.ofLp_add]
      change C b = C k + C r
      rw [hkc, hrc]
      funext i
      change C b i = kC i + rC i
      by_cases hi : ev i = 0 <;> simp [kC, rC, hi]
    have hGk : G.mulVec k = 0 := by
      apply hCinj
      funext i
      rw [hdiag, hkc]
      have hzero : C 0 i = 0 := by simp [C, T, WithLp.toLp_zero, WithLp.ofLp_zero]
      rw [hzero]
      by_cases hi : ev i = 0 <;> simp [kC, hi]
    have hk : X.mulVec k = 0 := by
      have he := henergy k
      rw [hGk, dotProduct_zero, hsq] at he
      funext i
      change X.mulVec k i = 0
      have hi : (X.mulVec k i) ^ 2 ≤ ∑ j, (X.mulVec k j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (X.mulVec k j)) (Finset.mem_univ i)
      nlinarith only [hi, he, sq_nonneg (X.mulVec k i)]
    refine ⟨k, r, hbr, hk, ?_, ?_⟩
    · rw [hnorm b, hnorm k, hnorm r, hkc, hrc, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi0 : ev i = 0 <;> simp [kC, rC, hi0]
    · have he : lassoL2Norm (X.mulVec b) ^ 2 = ∑ i, ev i * (C b i) ^ 2 := by
        rw [← henergy, ← hd b (G.mulVec b)]
        unfold dotProduct
        apply Finset.sum_congr rfl
        intro i hi
        rw [hdiag]
        ring
      rw [he, hnorm r, hrc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hi0 : ev i = 0
      · simp [rC, hi0]
      · simpa only [rC, if_neg hi0] using
          mul_le_mul_of_nonneg_right (heval i hi0) (sq_nonneg (C b i))
  obtain ⟨k, r, hbr, hk, hpyth, hgap⟩ := hsplit
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hkr (i : Fin p) : k i = b i - r i := by
    have h := congrFun hbr i
    change b i = k i + r i at h
    linarith
  let L (v : LassoVec p) : ℝ := ∑ i, |v i|
  have hL0 (v : LassoVec p) : 0 ≤ L v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLk : L k ≤ L b + L r := by
    unfold L
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [hkr i, sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le (b i) (-r i)
  have hLksq : L k ^ 2 ≤ 2 * L b ^ 2 + 2 * L r ^ 2 := by
    calc
      _ ≤ (L b + L r) ^ 2 := by
        exact pow_le_pow_left₀ (hL0 k) hLk 2
      _ ≤ _ := by nlinarith [sq_nonneg (L b - L r)]
  have hLr : L r ^ 2 ≤ (p : ℝ) * lassoL2Norm r ^ 2 := by
    simpa [L, hsq, sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
        (fun _ => (1 : ℝ)) (fun i => |r i|))
  have hk' : lassoL2Norm k ^ 2 ≤ c1 * L k ^ 2 / (p : ℝ) := hKernel k hk
  have hbound : lassoL2Norm k ^ 2 ≤ (2 * c1 / (p : ℝ)) * L b ^ 2 +
      2 * c1 * lassoL2Norm r ^ 2 := by
    apply (le_div_iff₀ hpR).mp at hk'
    have h' : L k ^ 2 ≤ 2 * L b ^ 2 + 2 * ((p : ℝ) * lassoL2Norm r ^ 2) := by
      linarith only [hLksq, hLr]
    have hmul := mul_le_mul_of_nonneg_left h' hc1.le
    calc
      _ ≤ (c1 * (2 * L b ^ 2 + 2 * ((p : ℝ) * lassoL2Norm r ^ 2))) / (p : ℝ) :=
        (le_div_iff₀ hpR).2 (hk'.trans hmul)
      _ = _ := by field_simp
  have hr' : lassoL2Norm r ^ 2 ≤ lassoL2Norm (X.mulVec b) ^ 2 / a :=
    (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hgap)
  have hmul := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 1 + 2 * c1 by positivity)
  change lassoL2Norm b ^ 2 ≤ (2 * c1 / (p : ℝ)) * L b ^ 2 + _
  rw [hpyth]
  calc
    _ ≤ (2 * c1 / (p : ℝ)) * L b ^ 2 + (1 + 2 * c1) * lassoL2Norm r ^ 2 := by
      linarith only [hbound]
    _ ≤ _ := by
      convert add_le_add_left hmul ((2 * c1 / (p : ℝ)) * L b ^ 2) using 1 <;> ring
  /- @proof-region region.target-node.session.d77f76f33d673b27 end -/

end

end Statlib.Imported

