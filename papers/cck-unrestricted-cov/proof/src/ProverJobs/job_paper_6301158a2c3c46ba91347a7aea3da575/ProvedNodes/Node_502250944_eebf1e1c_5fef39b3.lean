import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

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
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem restoration_directional_integral_taylor_eebf1e1c : ∀ (r : ℕ) (f : Support r → ℝ) (hf : ContDiff ℝ 4 f)
    (x z w : Support r) (g : ℝ),
    (iteratedFDeriv ℝ 2 f (x + g • z) ![w, w] - iteratedFDeriv ℝ 2 f x ![w, w] =
      g * iteratedFDeriv ℝ 3 f x ![w, w, z] +
        g ^ 2 * (∫ s in (0 : ℝ)..1,
          (1 - s) * iteratedFDeriv ℝ 4 f (x + (s * g) • z) ![w, w, z, z])) ∧
    (iteratedFDeriv ℝ 3 f (x + g • z) ![w, w, w] - iteratedFDeriv ℝ 3 f x ![w, w, w] =
      g * (∫ s in (0 : ℝ)..1,
        iteratedFDeriv ℝ 4 f (x + (s * g) • z) ![w, w, w, z])) := by
  /- @proof-region region.target-node.session.19403ba6a1a1f303 begin -/
  intro r f hf x z w g
  let L : ℝ → Support r := fun s => x + (s * g) • z
  have hL : ∀ s : ℝ, HasDerivAt L (g • z) s := by
    intro s
    have hs : HasDerivAt (fun t : ℝ => t * g) g s := by
      simpa using (hasDerivAt_id s).mul_const g
    simpa [L] using (hs.smul (hasDerivAt_const s z)).const_add x
  have hdiff (n : ℕ) (hn : (n : WithTop ℕ∞) < 4) (v : Fin n → Support r)
      (s : ℝ) :
      HasDerivAt (fun t => iteratedFDeriv ℝ n f (L t) v)
        (g * iteratedFDeriv ℝ (n + 1) f (L s) (Fin.cons z v)) s := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Support r) ℝ v
    have hd := (hf.differentiable_iteratedFDeriv hn (L s)).hasFDerivAt
    have hc := ev.hasFDerivAt.comp_hasDerivAt s (hd.comp_hasDerivAt s (hL s))
    rw [iteratedFDeriv_succ_apply_left]
    simpa [ev] using hc
  have hcont (v : Fin 4 → Support r) :
      Continuous (fun s => iteratedFDeriv ℝ 4 f (L s) v) := by
    have hLc : Continuous L := continuous_iff_continuousAt.mpr fun s => (hL s).continuousAt
    have hf4 : Continuous (iteratedFDeriv ℝ 4 f) := hf.continuous_iteratedFDeriv' 
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => Support r) ℝ v).continuous.comp
      (hf4.comp hLc)
  have hswap (n : ℕ) (hn : (2 : WithTop ℕ∞) + (n : WithTop ℕ∞) ≤ 4)
      (y a b : Support r) (v : Fin n → Support r) :
      iteratedFDeriv ℝ (n + 2) f y (Fin.cons a (Fin.cons b v)) =
        iteratedFDeriv ℝ (n + 2) f y (Fin.cons b (Fin.cons a v)) := by
    have hcd : ContDiff ℝ 2 (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right hn
    have hsym := hcd.contDiffAt.isSymmSndFDerivAt (x := y) (by norm_num)
    let C := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => Support r) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp : iteratedFDeriv ℝ (n + 1) f = C ∘ fderiv ℝ (iteratedFDeriv ℝ n f) :=
      iteratedFDeriv_succ_eq_comp_left
    have hfd : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
    have hD : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) y =
        C.comp (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y) := by
      rw [hcomp]
      have hd : HasFDerivAt (fderiv ℝ (iteratedFDeriv ℝ n f))
          (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y) y :=
        DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Support r)
          (F := Support r →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Support r) ℝ)
          (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x := y) hfd
      have hC : HasFDerivAt (⇑C) C (fderiv ℝ (iteratedFDeriv ℝ n f) y) :=
        ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
          (E := Support r →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Support r) ℝ)
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Support r) ℝ) C
      have hh : HasFDerivAt (⇑C ∘ fderiv ℝ (iteratedFDeriv ℝ n f))
          (C.comp (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y)) y :=
        HasFDerivAt.comp (𝕜 := ℝ) (E := Support r)
          (F := Support r →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Support r) ℝ)
          (G := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Support r) ℝ)
          (f := fderiv ℝ (iteratedFDeriv ℝ n f))
          (f' := fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y) (g := C) (g' := C) y hC hd
      exact hh.fderiv
    have he (u t : Support r) :
        iteratedFDeriv ℝ (n + 2) f y (Fin.cons u (Fin.cons t v)) =
          ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y u) t) v := by
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons, hD]
      change ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => Support r) ℝ).symm
        (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) y u)) (Fin.cons t v) = _
      rw [continuousMultilinearCurryLeftEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons]
    rw [he, he, hsym.eq a b]
  have hprepend (n : ℕ) (hn : (n : WithTop ℕ∞) < 4) (u v : Fin n → Support r)
      (h : ∀ y, iteratedFDeriv ℝ n f y u = iteratedFDeriv ℝ n f y v)
      (y a : Support r) :
      iteratedFDeriv ℝ (n + 1) f y (Fin.cons a u) =
        iteratedFDeriv ℝ (n + 1) f y (Fin.cons a v) := by
    let ev (t : Fin n → Support r) :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Support r) ℝ t
    have hfun : ev u ∘ iteratedFDeriv ℝ n f = ev v ∘ iteratedFDeriv ℝ n f := funext h
    have hd := hf.differentiable_iteratedFDeriv hn y
    have he := congrArg (fun F : Support r → ℝ => fderiv ℝ F y a) hfun
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      Fin.cons_zero, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons]
    simpa only [fderiv_comp y (ev u).differentiableAt hd,
      fderiv_comp y (ev v).differentiableAt hd, ContinuousLinearMap.fderiv] using he
  have hrot3 (y a b c : Support r) :
      iteratedFDeriv ℝ 3 f y ![a, b, c] = iteratedFDeriv ℝ 3 f y ![b, c, a] := by
    calc
      _ = iteratedFDeriv ℝ 3 f y ![b, a, c] := hswap 1 (by norm_num) y a b ![c]
      _ = _ := hprepend 2 (by norm_num) ![a, c] ![c, a]
        (fun p => hswap 0 (by norm_num) p a c ![]) y b
  have hrot4 (y a b c d : Support r) :
      iteratedFDeriv ℝ 4 f y ![a, b, c, d] = iteratedFDeriv ℝ 4 f y ![b, c, d, a] := by
    calc
      _ = iteratedFDeriv ℝ 4 f y ![b, a, c, d] := hswap 2 (by norm_num) y a b ![c, d]
      _ = _ := hprepend 3 (by norm_num) ![a, c, d] ![c, d, a]
        (fun p => hrot3 p a c d) y b
  let U : ℝ → ℝ := fun s => iteratedFDeriv ℝ 2 f (L s) ![w, w]
  let A : ℝ → ℝ := fun s => g * iteratedFDeriv ℝ 3 f (L s) ![w, w, z]
  let B : ℝ → ℝ := fun s => iteratedFDeriv ℝ 4 f (L s) ![w, w, z, z]
  let V : ℝ → ℝ := fun s => iteratedFDeriv ℝ 3 f (L s) ![w, w, w]
  let D : ℝ → ℝ := fun s => iteratedFDeriv ℝ 4 f (L s) ![w, w, w, z]
  have hU (s : ℝ) : HasDerivAt U (A s) s := by
    have h : HasDerivAt U (g * iteratedFDeriv ℝ 3 f (L s) ![z, w, w]) s :=
      hdiff 2 (by norm_num) ![w, w] s
    rwa [hrot3 (L s) z w w] at h
  have hA (s : ℝ) : HasDerivAt A (g ^ 2 * B s) s := by
    have h : HasDerivAt (fun t => iteratedFDeriv ℝ 3 f (L t) ![w, w, z])
        (g * iteratedFDeriv ℝ 4 f (L s) ![z, w, w, z]) s :=
      hdiff 3 (by norm_num) ![w, w, z] s
    rw [hrot4 (L s) z w w z] at h
    simpa only [A, B, pow_two, mul_assoc] using h.const_mul g
  have hV (s : ℝ) : HasDerivAt V (g * D s) s := by
    have h : HasDerivAt V (g * iteratedFDeriv ℝ 4 f (L s) ![z, w, w, w]) s :=
      hdiff 3 (by norm_num) ![w, w, w] s
    rwa [hrot4 (L s) z w w w] at h
  let W : ℝ → ℝ := fun s => U s + (1 - s) * A s
  have hW (s : ℝ) : HasDerivAt W (g ^ 2 * ((1 - s) * B s)) s := by
    have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have he := (hU s).add (hs.mul (hA s))
    convert he using 1 <;> ring
  have hIW := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hW s)
    ((continuous_const.mul ((continuous_const.sub continuous_id).mul (hcont ![w, w, z, z]))).intervalIntegrable 0 1)
  have hIV := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hV s) ((continuous_const.mul (hcont ![w, w, w, z])).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hIW hIV
  have hTW : U 1 - U 0 = A 0 + g ^ 2 * (∫ s in (0 : ℝ)..1, (1 - s) * B s) := by
    have h : g ^ 2 * (∫ s in (0 : ℝ)..1, (1 - s) * B s) = U 1 - (U 0 + A 0) := by
      simpa only [W, sub_self, zero_mul, add_zero, sub_zero, one_mul] using hIW
    linarith only [h]
  constructor
  · simpa only [U, A, B, L, zero_mul, one_mul, zero_smul, add_zero] using hTW
  · simpa only [V, D, L, zero_mul, one_mul, zero_smul, add_zero] using hIV.symm
  /- @proof-region region.target-node.session.19403ba6a1a1f303 end -/

end

end Statlib.Imported

