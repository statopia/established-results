import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

set_option autoImplicit false in
theorem smoother_derivative_bounds_1ba701be : ∀ (p : ℕ) (hp : 1 ≤ p) (h : ℝ) (hh : 0 < h),
    ∃ C : ℕ → ℝ, (∀ m : ℕ, m ≤ 4 → 0 ≤ C m) ∧
      ∀ (r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ) (a : Fin (p + p) → ℝ),
        let F : Support r → ℝ := smoother Gamma a h
        let pi : Fin (p + p) → Support r → ℝ :=
          fun j x => F x * Real.exp ((face Gamma j x - a j) / h)
        let W1 : Fin (p + p) → Support r → ℝ := fun j x => F x * pi j x
        let W2 : Fin (p + p) → Fin (p + p) → Support r → ℝ :=
          fun j k x => F x * pi j x * pi k x
        ContDiff ℝ ∞ F ∧
          (∀ (x : Support r) (j : Fin (p + p)), |W1 j x| ≤ 1) ∧
          (∀ (x : Support r) (j k : Fin (p + p)), |W2 j k x| ≤ 1) ∧
          (∀ m : ℕ, m ≤ 4 → ∀ (x : Support r) (w : Fin m → Support r),
            |iteratedFDeriv ℝ m F x w| ≤ C m * ∏ l : Fin m, faceNorm Gamma (w l)) ∧
          (∀ (x u : Support r),
            fderiv ℝ F x u = -(h⁻¹) * ∑ j : Fin (p + p), face Gamma j u * W1 j x) ∧
          (∀ (x u v : Support r),
            iteratedFDeriv ℝ 2 F x ![u, v] = (h ^ (2 : ℕ))⁻¹ *
              (2 * (∑ j : Fin (p + p), ∑ k : Fin (p + p),
                face Gamma j u * face Gamma k v * W2 j k x) -
                (∑ j : Fin (p + p), face Gamma j u * face Gamma j v * W1 j x))) := by
  /- @proof-region region.target-node.session.b8755edd98c059dc begin -/
  intro p hp h hh
  let K : ℕ → ℕ → ℝ := fun m => Nat.rec (fun _ : ℕ => (1 : ℝ))
    (fun _ k l => h⁻¹ * ((l : ℝ) * k l + ((l : ℝ) + 1) * (↑(p + p) : ℝ) * k (l + 1))) m
  have hK (m l : ℕ) : 0 ≤ K m l := by
    induction m generalizing l with
    | zero => exact zero_le_one
    | succ m ih =>
      change 0 ≤ h⁻¹ * ((l : ℝ) * K m l + ((l : ℝ) + 1) * (↑(p + p) : ℝ) * K m (l + 1))
      have := ih l
      have := ih (l + 1)
      positivity
  refine ⟨fun m => K m 0, fun m _ => hK m 0, ?_⟩
  intro r Gamma a
  dsimp only
  let J := Fin (p + p)
  let A (j : J) : Support r →L[ℝ] ℝ :=
    ∑ k : Fin r, signedNormal Gamma j k • EuclideanSpace.proj (𝕜 := ℝ) k
  have hA (j : J) (x : Support r) : A j x = face Gamma j x := by
    simp [A, face, EuclideanSpace.proj]
  have hface (j : J) (x : Support r) : |face Gamma j x| ≤ faceNorm Gamma x :=
    norm_le_pi_norm (fun j : Fin (p + p) => face Gamma j x) j
  let E (j : J) (x : Support r) := Real.exp ((face Gamma j x - a j) / h)
  let N (x : Support r) := 1 + ∑ j : J, E j x
  let F := smoother Gamma a h
  let P (j : J) (x : Support r) := F x * E j x
  have hEpos (j : J) (x : Support r) : 0 < E j x := Real.exp_pos _
  have hN1 (x : Support r) : 1 ≤ N x := by
    have H : 0 ≤ ∑ j : J, E j x := Finset.sum_nonneg (fun j _ => (hEpos j x).le)
    dsimp [N]
    linarith
  have hNpos (x : Support r) : 0 < N x := lt_of_lt_of_le zero_lt_one (hN1 x)
  have hFpos (x : Support r) : 0 < F x := inv_pos.mpr (hNpos x)
  have hF1 (x : Support r) : F x ≤ 1 := by
    change (N x)⁻¹ ≤ 1
    simpa using (inv_le_inv₀ (hNpos x) zero_lt_one).mpr (hN1 x)
  have hPpos (j : J) (x : Support r) : 0 ≤ P j x := mul_nonneg (hFpos x).le (hEpos j x).le
  have hP1 (j : J) (x : Support r) : P j x ≤ 1 := by
    have H : E j x ≤ ∑ k : J, E k x :=
      Finset.single_le_sum (fun k _ => (hEpos k x).le) (Finset.mem_univ j)
    change (N x)⁻¹ * E j x ≤ 1
    calc
      _ ≤ (N x)⁻¹ * N x := mul_le_mul_of_nonneg_left (by dsimp [N]; linarith) (inv_nonneg.mpr (hNpos x).le)
      _ = 1 := inv_mul_cancel₀ (hNpos x).ne'
  have hEc (j : J) : ContDiff ℝ ∞ (E j) := by
    have H : ContDiff ℝ ∞ (fun x : Support r => ((A j) x - a j) * h⁻¹) :=
      ((A j).contDiff.sub contDiff_const).mul contDiff_const
    simpa only [E, div_eq_mul_inv, hA] using H.exp
  have hNc : ContDiff ℝ ∞ N := by
    unfold N
    fun_prop (disch := assumption)
  have hFc : ContDiff ℝ ∞ F := hNc.inv (fun x => (hNpos x).ne')
  let B (x : Support r) : Support r →L[ℝ] ℝ := ∑ j : J, (E j x * h⁻¹) • A j
  let D (x : Support r) : Support r →L[ℝ] ℝ := -(F x ^ 2) • B x
  have hEd (j : J) (x : Support r) : HasFDerivAt (E j) ((E j x * h⁻¹) • A j) x := by
    have H := (((A j).hasFDerivAt (x := x)).sub_const (a j)).mul_const h⁻¹
    simpa only [E, hA, div_eq_mul_inv, smul_smul] using H.exp
  have hNd (x : Support r) : HasFDerivAt N (B x) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hEd j x)).const_add 1
  have hFd (x : Support r) : HasFDerivAt F (D x) x := by
    change HasFDerivAt ((fun y : ℝ => y⁻¹) ∘ N) (-((N x)⁻¹ ^ 2) • B x) x
    simpa only [inv_pow] using (hasDerivAt_inv (hNpos x).ne').comp_hasFDerivAt x (hNd x)
  have hD (x u : Support r) : D x u = -(h⁻¹) * ∑ j : J, face Gamma j u * (F x * P j x) := by
    simp only [D, B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hA]
    simp only [Finset.mul_sum, P]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let G {l : ℕ} (b : Fin l → J) (x : Support r) :=
    Real.exp (∑ i : Fin l, (face Gamma (b i) x - a (b i)) / h)
  let U {l : ℕ} (b : Fin l → J) (x : Support r) := F x ^ (l + 1) * G b x
  have hGcons {l : ℕ} (b : Fin l → J) (j : J) (x : Support r) :
      G (Fin.cons j b) x = E j x * G b x := by
    simp [G, E, Fin.sum_univ_succ, Real.exp_add]
  have hUeq {l : ℕ} (b : Fin l → J) (x : Support r) :
      U b x = F x * ∏ i : Fin l, P (b i) x := by
    induction l with
    | zero => simp [U, G]
    | succ l ih =>
      rw [← Fin.cons_self_tail b, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have H : U (Fin.cons (b 0) (Fin.tail b)) x = P (b 0) x * U (Fin.tail b) x := by
        simp only [U, hGcons, P, pow_succ (F x) (l + 1)]
        ring
      rw [H, ih]
      ring
  have hUcons {l : ℕ} (b : Fin l → J) (j : J) (x : Support r) :
      U (Fin.cons j b) x = P j x * U b x := by
    simp only [hUeq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hU0 (x : Support r) : U (fun i : Fin 0 => i.elim0) x = F x := by
    simp [hUeq]
  have hUb {l : ℕ} (b : Fin l → J) (x : Support r) : |U b x| ≤ 1 := by
    rw [hUeq, abs_of_nonneg (mul_nonneg (hFpos x).le (Finset.prod_nonneg (fun i _ => hPpos (b i) x)))]
    exact mul_le_one₀ (hF1 x) (Finset.prod_nonneg (fun i _ => hPpos (b i) x))
      (Finset.prod_le_one (fun i _ => hPpos (b i) x) (fun i _ => hP1 (b i) x))
  have hGc {l : ℕ} (b : Fin l → J) : ContDiff ℝ ∞ (G b) := by
    unfold G
    simp only [← hA, div_eq_mul_inv]
    fun_prop
  have hUc {l : ℕ} (b : Fin l → J) : ContDiff ℝ ∞ (U b) :=
    (hFc.pow _).mul (hGc b)
  let Q {l : ℕ} (b : Fin l → J) : Support r →L[ℝ] ℝ := ∑ i : Fin l, A (b i)
  have hQ {l : ℕ} (b : Fin l → J) (u : Support r) :
      Q b u = ∑ i : Fin l, face Gamma (b i) u := by
    simp only [Q, ContinuousLinearMap.sum_apply, hA]
  have hGd {l : ℕ} (b : Fin l → J) (x : Support r) :
      HasFDerivAt (G b) ((G b x * h⁻¹) • Q b) x := by
    have H := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin l)))
      (fun i _ => ((A (b i)).hasFDerivAt (x := x)).sub_const (a (b i)))
    have H' := (H.mul_const h⁻¹).exp
    simpa only [G, Q, div_eq_mul_inv, ← Finset.sum_mul, ← hA, smul_smul] using H'
  have hUd {l : ℕ} (b : Fin l → J) (x u : Support r) :
      fderiv ℝ (U b) x u = h⁻¹ * ((∑ i : Fin l, face Gamma (b i) u) * U b x -
        ((l : ℝ) + 1) * ∑ j : J, face Gamma j u * U (Fin.cons j b) x) := by
    have H := ((hFd x).pow (l + 1)).mul (hGd b x)
    change HasFDerivAt (U b) _ x at H
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hQ, hD, hUcons, P, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have H₁ : (∑ j : J, face Gamma j u * (F x * E j x * U b x)) =
        (F x ^ l * G b x) * ∑ j : J, face Gamma j u * (F x * (F x * E j x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [U]
      rw [pow_succ (F x) l]
      ring
    rw [H₁]
    dsimp [U]
    ring
  let I (m : ℕ) (f : Support r → ℝ) (x : Support r) (w : Fin m → Support r) :=
    iteratedFDeriv ℝ m f x w
  have hOrd (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hIright (m : ℕ) (f : Support r → ℝ) (hf : ContDiff ℝ ∞ f)
      (x : Support r) (w : Fin (m + 1) → Support r) :
      I (m + 1) f x w = I m (fun y => fderiv ℝ f y (w (Fin.last m))) x (Fin.init w) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (w (Fin.last m))
    have H : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have He := ev.iteratedFDeriv_comp_left H.contDiffAt (i := m) (hOrd m) (x := x)
    change iteratedFDeriv ℝ m (fun y => fderiv ℝ f y (w (Fin.last m))) x = _ at He
    unfold I
    rw [iteratedFDeriv_succ_apply_right, He]
    rfl
  have hImul (m : ℕ) (f : Support r → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ)
      (x : Support r) (w : Fin m → Support r) :
      I m (fun y => c * f y) x w = c * I m f x w := by
    change iteratedFDeriv ℝ m (c • f) x w = _
    rw [iteratedFDeriv_const_smul_apply ((hf.of_le (hOrd m)).contDiffAt)]
    rfl
  have hIsum (m : ℕ) (f : J → Support r → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
      (x : Support r) (w : Fin m → Support r) :
      I m (fun y => ∑ j : J, f j y) x w = ∑ j : J, I m (f j) x w := by
    unfold I
    rw [iteratedFDeriv_sum (u := Finset.univ) (fun j _ => (hf j).of_le (hOrd m))]
    simp only [Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
  have hIadd (m : ℕ) (f g : Support r → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (x : Support r) (w : Fin m → Support r) :
      I m (fun y => f y + g y) x w = I m f x w + I m g x w := by
    change iteratedFDeriv ℝ m (f + g) x w = _
    rw [iteratedFDeriv_add_apply ((hf.of_le (hOrd m)).contDiffAt)
      ((hg.of_le (hOrd m)).contDiffAt)]
    rfl
  have hStep (m l : ℕ) (b : Fin l → J) (x u : Support r) (w : Fin m → Support r) :
      I m (fun y => fderiv ℝ (U b) y u) x w =
        h⁻¹ * ((∑ i : Fin l, face Gamma (b i) u) * I m (U b) x w -
          ((l : ℝ) + 1) * ∑ j : J, face Gamma j u * I m (U (Fin.cons j b)) x w) := by
    let c : ℝ := ∑ i : Fin l, face Gamma (b i) u
    let f (y : Support r) := c * U b y
    let g (j : J) (y : Support r) := face Gamma j u * U (Fin.cons j b) y
    let t (y : Support r) := -((l : ℝ) + 1) * ∑ j : J, g j y
    have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hUc b)
    have hg (j : J) : ContDiff ℝ ∞ (g j) := contDiff_const.mul (hUc (Fin.cons j b))
    have hs : ContDiff ℝ ∞ (fun y => ∑ j : J, g j y) := by fun_prop (disch := assumption)
    have ht : ContDiff ℝ ∞ t := contDiff_const.mul hs
    have H : (fun y => fderiv ℝ (U b) y u) = (fun y => h⁻¹ * (f y + t y)) := by
      funext y
      rw [hUd]
      dsimp [f, t, g, c]
      ring
    rw [H, hImul m _ (hf.add ht), hIadd m f t hf ht]
    change h⁻¹ * (I m (fun y => c * U b y) x w + I m (fun y => -((l : ℝ) + 1) * ∑ j : J, g j y) x w) = _
    rw [hImul m _ (hUc b), hImul m _ hs, hIsum m g hg]
    have hgI (j : J) : I m (g j) x w = face Gamma j u * I m (U (Fin.cons j b)) x w :=
      hImul m _ (hUc (Fin.cons j b)) _ x w
    simp only [hgI, c]
    ring
  have hBound (m : ℕ) : ∀ (l : ℕ) (b : Fin l → J) (x : Support r) (w : Fin m → Support r),
      |I m (U b) x w| ≤ K m l * ∏ i : Fin m, faceNorm Gamma (w i) := by
    induction m with
    | zero =>
      intro l b x w
      simpa [I, K, iteratedFDeriv_zero_apply] using hUb b x
    | succ m ih =>
      intro l b x w
      let u := w (Fin.last m)
      let v := Fin.init w
      let R := ∏ i : Fin m, faceNorm Gamma (v i)
      have hR : 0 ≤ R := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      have hu : 0 ≤ faceNorm Gamma u := norm_nonneg _
      have hh' : 0 ≤ h⁻¹ := by positivity
      have hl : 0 ≤ (l : ℝ) + 1 := by positivity
      have hL : |∑ i : Fin l, face Gamma (b i) u| ≤ (l : ℝ) * faceNorm Gamma u := by
        calc
          _ ≤ ∑ i : Fin l, |face Gamma (b i) u| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin l, faceNorm Gamma u := Finset.sum_le_sum (fun i _ => hface (b i) u)
          _ = _ := by simp [nsmul_eq_mul]
      have hJ : |∑ j : J, face Gamma j u * I m (U (Fin.cons j b)) x v| ≤
          (↑(p + p) : ℝ) * (faceNorm Gamma u * (K m (l + 1) * R)) := by
        calc
          _ ≤ ∑ j : J, |face Gamma j u * I m (U (Fin.cons j b)) x v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : J, faceNorm Gamma u * (K m (l + 1) * R) := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (hface j u) (ih (l + 1) (Fin.cons j b) x v) (abs_nonneg _) hu
          _ = _ := by simp [J, nsmul_eq_mul]
      rw [hIright m _ (hUc b), hStep]
      change |h⁻¹ * ((∑ i : Fin l, face Gamma (b i) u) * I m (U b) x v -
          ((l : ℝ) + 1) * ∑ j : J, face Gamma j u * I m (U (Fin.cons j b)) x v)| ≤ _
      rw [abs_mul, abs_of_nonneg hh']
      calc
        _ ≤ h⁻¹ * (|(∑ i : Fin l, face Gamma (b i) u) * I m (U b) x v| +
            |((l : ℝ) + 1) * ∑ j : J, face Gamma j u * I m (U (Fin.cons j b)) x v|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hh'
        _ ≤ h⁻¹ * (((l : ℝ) * faceNorm Gamma u) * (K m l * R) +
            ((l : ℝ) + 1) * ((↑(p + p) : ℝ) * (faceNorm Gamma u * (K m (l + 1) * R)))) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl]
          apply mul_le_mul_of_nonneg_left _ hh'
          apply add_le_add
          · exact mul_le_mul hL (ih l b x v) (abs_nonneg _) (mul_nonneg (by positivity) hu)
          · exact mul_le_mul_of_nonneg_left hJ hl
        _ = _ := by
          rw [Fin.prod_univ_castSucc]
          change _ = (h⁻¹ * ((l : ℝ) * K m l + ((l : ℝ) + 1) * (↑(p + p) : ℝ) * K m (l + 1))) *
            (R * faceNorm Gamma u)
          ring
  have hF0 : U (fun i : Fin 0 => i.elim0) = F := funext hU0
  refine ⟨hFc, ?_, ?_, ?_, ?_, ?_⟩
  · intro x j
    change |F x * P j x| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hFpos x).le (hPpos j x))]
    exact mul_le_one₀ (hF1 x) (hPpos j x) (hP1 j x)
  · intro x j k
    change |F x * P j x * P k x| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hFpos x).le (hPpos j x)) (hPpos k x))]
    exact mul_le_one₀ (mul_le_one₀ (hF1 x) (hPpos j x) (hP1 j x)) (hPpos k x) (hP1 k x)
  · intro m hm x w
    simpa only [hF0] using hBound m 0 (fun i : Fin 0 => i.elim0) x w
  · intro x u
    rw [(hFd x).fderiv]
    exact hD x u
  · intro x u v
    let b₀ : Fin 0 → J := fun i => i.elim0
    let b₁ (j : J) : Fin 1 → J := Fin.cons j b₀
    let S (j k : J) := face Gamma j u * face Gamma k v * (F x * P j x * P k x)
    let T (j : J) := face Gamma j u * face Gamma j v * (F x * P j x)
    have hF' : U b₀ = F := hF0
    have hU₁ (j : J) : U (b₁ j) x = F x * P j x := by
      dsimp only [b₁]
      rw [hUcons, hF']
      ring
    have hU₂ (k j : J) : U (Fin.cons k (b₁ j)) x = F x * P k x * P j x := by
      rw [hUcons, hU₁]
      ring
    have hlast : (![u, v] : Fin 2 → Support r) (Fin.last 1) = v := rfl
    have hfirst : Fin.init (![u, v] : Fin 2 → Support r) 0 = u := rfl
    have H (j : J) : face Gamma j v * fderiv ℝ (U (b₁ j)) x u =
        h⁻¹ * (T j - 2 * ∑ k : J, S k j) := by
      rw [hUd]
      have Hsum : (∑ k : J, face Gamma j v * (face Gamma k u * U (Fin.cons k (b₁ j)) x)) =
          ∑ k : J, S k j := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hU₂]
        dsimp [S]
        ring
      rw [← Finset.mul_sum] at Hsum
      simp only [Fin.sum_univ_one, b₁, Fin.cons_zero] at *
      rw [← Hsum]
      dsimp [T]
      rw [show U (Fin.cons j b₀) x = F x * P j x from hU₁ j]
      norm_num
      ring
    have Hswap : (∑ j : J, ∑ k : J, S k j) = ∑ j : J, ∑ k : J, S j k := Finset.sum_comm
    change I 2 F x ![u, v] = (h ^ (2 : ℕ))⁻¹ * (2 * (∑ j : J, ∑ k : J, S j k) - ∑ j : J, T j)
    rw [← hF', hIright 1 _ (hUc b₀), hlast, hStep]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, Nat.cast_zero, zero_add, one_mul,
      zero_sub, I, iteratedFDeriv_one_apply, hfirst]
    change h⁻¹ * -(∑ j : J, face Gamma j v * fderiv ℝ (U (b₁ j)) x u) = _
    simp only [H, ← Finset.mul_sum, Finset.sum_sub_distrib, Hswap]
    rw [← inv_pow]
    ring
  /- @proof-region region.target-node.session.b8755edd98c059dc end -/

end

end Statlib.Imported

