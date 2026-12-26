import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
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

set_option autoImplicit false in
theorem g2_fourth_derivative_face_decomposition_f42ff0b9 : ∀ (m r : ℕ) (U : Fin m → g2Space r) (hU : ∀ j : Fin m, ‖U j‖ = 1)
    (b : Fin m → ℝ) (ell : ℝ) (hell : 0 < ell) (x d z w : g2Space r),
    g2TotalIntegrand U b ell x d z w =
      g2SingleIntegrand U b ell x d z w +
        (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
          g2PairIntegrand U b ell j k x d z w) := by
  /- @proof-region region.target-node.session.f79683d02860a4cd begin -/
  intro m r U hU b ell hell x d z w
  let L (j : Fin m) : g2Space r →L[ℝ] ℝ :=
    ∑ i : Fin r, (U j i) • EuclideanSpace.proj i
  have hL (j : Fin m) (v : g2Space r) : L j v = g2Dot (U j) v := by
    simp [L, g2Dot, ContinuousLinearMap.sum_apply]
  have hdiag (j : Fin m) : g2Dot (U j) (U j) = 1 := by
    calc
      g2Dot (U j) (U j) = inner ℝ (U j) (U j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [g2Dot, dotProduct]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hU]; norm_num
  let E := g2FaceExp U b ell
  let A (y : g2Space r) := 1 + ∑ j : Fin m, E j y
  let F := g2Smoother U b ell
  let P := g2Pi U b ell
  have hA (y : g2Space r) : A y ≠ 0 := by
    have h : 0 ≤ ∑ j : Fin m, E j y :=
      Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
    dsimp [A]
    linarith
  have hE' (j : Fin m) (y : g2Space r) :
      HasFDerivAt (E j) (E j y • (ell⁻¹ • L j)) y := by
    have h := (((L j).hasFDerivAt.sub_const (b j)).const_mul ell⁻¹).exp (x := y)
    change HasFDerivAt (fun v => Real.exp ((g2Dot (U j) v - b j) / ell)) _ y
    simpa only [E, g2FaceExp, hL, div_eq_inv_mul] using h
  let A' (y : g2Space r) : g2Space r →L[ℝ] ℝ :=
    ∑ j : Fin m, E j y • (ell⁻¹ • L j)
  have hA' (y : g2Space r) : HasFDerivAt A (A' y) y := by
    exact (HasFDerivAt.fun_sum (fun j _ => hE' j y)).const_add 1
  let F' (y : g2Space r) : g2Space r →L[ℝ] ℝ := -(A y ^ 2)⁻¹ • A' y
  have hF' (y : g2Space r) : HasFDerivAt F (F' y) y :=
    (hasDerivAt_inv (hA y)).comp_hasFDerivAt y (hA' y)
  let D := @g2Directional r
  let S (v y : g2Space r) := ∑ j : Fin m, E j y * g2Dot (U j) v
  let T (v t y : g2Space r) := ∑ j : Fin m, E j y * (g2Dot (U j) v * g2Dot (U j) t)
  have hFpow (y : g2Space r) : (A y ^ 2)⁻¹ = F y ^ 2 := by
    change (A y ^ 2)⁻¹ = (A y)⁻¹ ^ 2
    rw [inv_pow]
  have hAe (v y : g2Space r) : A' y v = ell⁻¹ * S v y := by
    simp only [A', S, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hFe (v y : g2Space r) : F' y v = -ell⁻¹ * (F y ^ 2 * S v y) := by
    simp only [F', ContinuousLinearMap.smul_apply, smul_eq_mul, hAe, hFpow]
    ring
  have hDF (v : g2Space r) : D v F = fun y => -ell⁻¹ * (F y ^ 2 * S v y) := by
    funext y
    change fderiv ℝ F y v = _
    rw [(hF' y).fderiv, hFe]
  let S' (v y : g2Space r) : g2Space r →L[ℝ] ℝ :=
    ∑ j : Fin m, (g2Dot (U j) v) • (E j y • (ell⁻¹ • L j))
  have hS' (v y : g2Space r) : HasFDerivAt (S v) (S' v y) y :=
    HasFDerivAt.fun_sum (fun j _ => (hE' j y).mul_const (g2Dot (U j) v))
  have hSe (v t y : g2Space r) : S' v y t = ell⁻¹ * T v t y := by
    simp only [S', T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let W (j : Fin m) (y : g2Space r) := F y * P j y
  let V (j k : Fin m) (y : g2Space r) := F y * P j y * P k y
  have hW (j : Fin m) : W j = fun y => F y ^ 2 * E j y := by
    funext y
    change F y * (F y * E j y) = _
    ring
  have hV (j k : Fin m) (y : g2Space r) : V j k y = F y ^ 3 * (E j y * E k y) := by
    change F y * (F y * E j y) * (F y * E k y) = _
    ring
  have hDW (j : Fin m) (y : g2Space r) : D (U j) (W j) y =
      ell⁻¹ * (F y ^ 2 * E j y) - 2 * ell⁻¹ * (F y ^ 3 * (E j y * S (U j) y)) := by
    rw [hW]
    change fderiv ℝ ((fun y => F y ^ 2) * E j) y (U j) = _
    rw [((hF' y).pow 2 |>.mul (hE' j y)).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hL, hdiag, hFe]
    norm_num
    <;> ring
  have hHess (y : g2Space r) : D z (D w F) y =
      ell⁻¹ ^ 2 * (2 * F y ^ 3 * (S z y * S w y) - F y ^ 2 * T w z y) := by
    rw [hDF w]
    change fderiv ℝ (fun v => -ell⁻¹ * (((fun t => F t ^ 2) * S w) v)) y z = _
    rw [((((hF' y).pow 2).mul (hS' w y)).const_mul (-ell⁻¹)).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hFe, hSe]
    norm_num
    <;> ring
  let K (j : Fin m) := Finset.univ.filter (fun k => j < k)
  let a (j : Fin m) := g2Dot (U j) z
  let c (j : Fin m) := g2Dot (U j) w
  let rho (j k : Fin m) := g2Dot (U j) (U k)
  let B (j k : Fin m) := g2Bilinear U j k z w
  have hrho (j k : Fin m) : rho k j = rho j k := by
    simp only [rho, g2Dot, mul_comm]
  have htri (G : Fin m → Fin m → ℝ) :
      (∑ j, ∑ k, G j k) = (∑ j, G j j) + ∑ j, ∑ k ∈ K j, (G j k + G k j) := by
    have hs (j : Fin m) : (∑ k, G j k) = G j j +
        (∑ k, if j < k then G j k else 0) + (∑ k, if k < j then G j k else 0) := by
      have h (k : Fin m) : G j k = (if j = k then G j k else 0) +
          (if j < k then G j k else 0) + (if k < j then G j k else 0) := by
        rcases lt_trichotomy j k with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne.symm, h.not_gt]
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        using Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h k)
    have hif (j k : Fin m) : (if j < k then G j k + G k j else 0) =
        (if j < k then G j k else 0) + (if j < k then G k j else 0) := by
      by_cases hjk : j < k <;> simp [hjk]
    simp only [hs, K, Finset.sum_filter, hif, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j k => if k < j then G j k else 0), add_assoc]
  let Q (y : g2Space r) (j k : Fin m) := E j y * E k y * (a j * c k)
  let R (y : g2Space r) (j k : Fin m) := E j y * E k y * (a j * c j * rho j k)
  have hQ (y : g2Space r) : S z y * S w y = ∑ j, ∑ k, Q y j k := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [Q, a, c]
    ring
  have hR (y : g2Space r) : (∑ j, a j * c j * (E j y * S (U j) y)) =
      ∑ j, ∑ k, R y j k := by
    simp only [S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [R]
    rw [← hrho]
    ring
  have hquad (y : g2Space r) : S z y * S w y =
      (∑ j, a j * c j * (E j y * S (U j) y)) +
        ∑ j, ∑ k ∈ K j, E j y * E k y * B j k := by
    rw [hQ, hR, htri (Q y), htri (R y)]
    have hd (j : Fin m) : Q y j j = R y j j := by simp [Q, R, rho, hdiag]
    simp only [hd, add_assoc]
    congr 1
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have hB : B j k = a j * c k + a k * c j - rho j k * (a j * c j + a k * c k) := rfl
    simp only [Q, R, hrho j k, hB]
    ring
  let C := 2 / ell ^ (2 : ℕ)
  have hC : C = 2 * ell⁻¹ ^ 2 := by simp [C, div_eq_mul_inv, inv_pow]
  have hdecomp : D z (D w F) = fun y =>
      -ell⁻¹ * (∑ j, a j * c j * D (U j) (W j) y) +
        ∑ j, ∑ k ∈ K j, (C * B j k) * V j k y := by
    funext y
    rw [hHess y, hquad y]
    simp only [hDW, hV, hC]
    have h1 : (∑ j, a j * c j *
          (ell⁻¹ * (F y ^ 2 * E j y) - 2 * ell⁻¹ * (F y ^ 3 * (E j y * S (U j) y)))) =
        ell⁻¹ * F y ^ 2 * T w z y - 2 * ell⁻¹ * F y ^ 3 *
          (∑ j, a j * c j * (E j y * S (U j) y)) := by
      simp only [T, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a, c]
      ring
    have h2 : (∑ j, ∑ k ∈ K j, (2 * ell⁻¹ ^ 2 * B j k) * (F y ^ 3 * (E j y * E k y))) =
        2 * ell⁻¹ ^ 2 * F y ^ 3 * (∑ j, ∑ k ∈ K j, E j y * E k y * B j k) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, h2]
    ring
  have hSmoothSum {ι : Type} (s : Finset ι) (G : ι → g2Space r → ℝ)
      (h : ∀ i, ContDiff ℝ ⊤ (G i)) : ContDiff ℝ ⊤ (fun y => ∑ i ∈ s, G i y) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ ⊤ (fun _ : g2Space r => (0 : ℝ)))
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
  have hSmoothE (j : Fin m) : ContDiff ℝ ⊤ (E j) := by
    change ContDiff ℝ ⊤ (fun y => Real.exp ((g2Dot (U j) y - b j) / ell))
    simp only [← hL, div_eq_inv_mul]
    exact (contDiff_const.mul ((L j).contDiff.sub contDiff_const)).exp
  have hSmoothF : ContDiff ℝ ⊤ F := by
    have h : ContDiff ℝ ⊤ A := contDiff_const.add (hSmoothSum Finset.univ E hSmoothE)
    exact h.inv hA
  have hSmoothP (j : Fin m) : ContDiff ℝ ⊤ (P j) := hSmoothF.mul (hSmoothE j)
  have hSmoothV (j k : Fin m) : ContDiff ℝ ⊤ (V j k) :=
    (hSmoothF.mul (hSmoothP j)).mul (hSmoothP k)
  have hSmoothD (v : g2Space r) (G : g2Space r → ℝ) (h : ContDiff ℝ ⊤ G) :
      ContDiff ℝ ⊤ (D v G) :=
    (h.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const
  have hSmoothDW (j : Fin m) : ContDiff ℝ ⊤ (D (U j) (W j)) :=
    hSmoothD _ _ (hSmoothF.mul (hSmoothP j))
  have hDAdd (G H : g2Space r → ℝ) (hG : ContDiff ℝ ⊤ G) (hH : ContDiff ℝ ⊤ H) :
      D d (fun y => G y + H y) = fun y => D d G y + D d H y := by
    funext y
    have hg := (hG.differentiable (by simp) y).hasFDerivAt
    have hh := (hH.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (G + H) y d = _
    rw [(hg.add hh).fderiv]
    rfl
  have hDMul (c₀ : ℝ) (G : g2Space r → ℝ) (hG : ContDiff ℝ ⊤ G) :
      D d (fun y => c₀ * G y) = fun y => c₀ * D d G y := by
    funext y
    have hg := (hG.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (fun v => c₀ * G v) y d = _
    rw [(hg.const_mul c₀).fderiv]
    rfl
  have hDSum {ι : Type} (s : Finset ι) (G : ι → g2Space r → ℝ)
      (h : ∀ i, ContDiff ℝ ⊤ (G i)) :
      D d (fun y => ∑ i ∈ s, G i y) = fun y => ∑ i ∈ s, D d (G i) y := by
    funext y
    have hf := HasFDerivAt.fun_sum (u := s)
      (fun i _ => ((h i).differentiable (by simp) y).hasFDerivAt)
    change fderiv ℝ (fun y => ∑ i ∈ s, G i y) y d = _
    rw [hf.fderiv, ContinuousLinearMap.sum_apply]
    rfl
  have hDDAdd (G H : g2Space r → ℝ) (hG : ContDiff ℝ ⊤ G) (hH : ContDiff ℝ ⊤ H) :
      D d (D d (fun y => G y + H y)) = fun y => D d (D d G) y + D d (D d H) y := by
    rw [hDAdd G H hG hH, hDAdd _ _ (hSmoothD _ _ hG) (hSmoothD _ _ hH)]
  have hDDMul (c₀ : ℝ) (G : g2Space r → ℝ) (hG : ContDiff ℝ ⊤ G) :
      D d (D d (fun y => c₀ * G y)) = fun y => c₀ * D d (D d G) y := by
    rw [hDMul c₀ G hG, hDMul _ _ (hSmoothD _ _ hG)]
  have hDDSum {ι : Type} (s : Finset ι) (G : ι → g2Space r → ℝ)
      (h : ∀ i, ContDiff ℝ ⊤ (G i)) :
      D d (D d (fun y => ∑ i ∈ s, G i y)) = fun y => ∑ i ∈ s, D d (D d (G i)) y := by
    rw [hDSum s G h, hDSum s _ (fun i => hSmoothD _ _ (h i))]
  have hStep (n : ℕ) (v : g2Space r) (p : Fin n → g2Space r) :
      (fun y => iteratedFDeriv ℝ (n + 1) F y (Fin.cons v p)) =
        D v (fun y => iteratedFDeriv ℝ n F y p) := by
    funext y
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    let J := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => g2Space r) ℝ p
    have hdiff := (ContDiff.differentiable_iteratedFDeriv (m := n)
      (by simp) hSmoothF y).hasFDerivAt
    have hd := J.hasFDerivAt.comp y hdiff
    change _ = fderiv ℝ (J ∘ iteratedFDeriv ℝ n F) y v
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have h0 : (fun y => iteratedFDeriv ℝ 0 F y ![]) = F := by
    funext y
    exact iteratedFDeriv_zero_apply ![]
  have hTotal : g2TotalIntegrand U b ell x d z w = D d (D d (D z (D w F))) x := by
    have hf : (fun y => iteratedFDeriv ℝ 4 F y
        (Fin.cons d (Fin.cons d (Fin.cons z (Fin.cons w ![]))))) =
        D d (D d (D z (D w F))) := by
      rw [hStep 3, hStep 2, hStep 1, hStep 0, h0]
    exact congrFun hf x
  let G (j : Fin m) := D (U j) (W j)
  let Gs (j : Fin m) (y : g2Space r) := (a j * c j) * G j y
  let Hp (j k : Fin m) (y : g2Space r) := (C * B j k) * V j k y
  let Hs (j : Fin m) (y : g2Space r) := ∑ k ∈ K j, Hp j k y
  let GS (y : g2Space r) := ∑ j, Gs j y
  let HS (y : g2Space r) := ∑ j, Hs j y
  have hg (j : Fin m) : ContDiff ℝ ⊤ (Gs j) := contDiff_const.mul (hSmoothDW j)
  have hp (j k : Fin m) : ContDiff ℝ ⊤ (Hp j k) := contDiff_const.mul (hSmoothV j k)
  have hh (j : Fin m) : ContDiff ℝ ⊤ (Hs j) := hSmoothSum (K j) (Hp j) (hp j)
  have hGS : ContDiff ℝ ⊤ GS := hSmoothSum Finset.univ Gs hg
  have hHS : ContDiff ℝ ⊤ HS := hSmoothSum Finset.univ Hs hh
  have hhess : D z (D w F) = fun y => -ell⁻¹ * GS y + HS y := hdecomp
  have hsg : D d (D d GS) = fun y => ∑ j, D d (D d (Gs j)) y :=
    hDDSum Finset.univ Gs hg
  have hsh : D d (D d HS) = fun y => ∑ j, D d (D d (Hs j)) y :=
    hDDSum Finset.univ Hs hh
  have hsp (j : Fin m) : D d (D d (Hs j)) = fun y => ∑ k ∈ K j, D d (D d (Hp j k)) y :=
    hDDSum (K j) (Hp j) (hp j)
  have hmg (j : Fin m) : D d (D d (Gs j)) = fun y => (a j * c j) * D d (D d (G j)) y :=
    hDDMul _ _ (hSmoothDW j)
  have hmp (j k : Fin m) : D d (D d (Hp j k)) = fun y => (C * B j k) * D d (D d (V j k)) y :=
    hDDMul _ _ (hSmoothV j k)
  rw [hTotal, hhess, hDDAdd (fun y => -ell⁻¹ * GS y) HS (contDiff_const.mul hGS) hHS,
    hDDMul (-ell⁻¹) GS hGS, hsg, hsh]
  simp only [hmg, hsp, hmp]
  rfl
  /- @proof-region region.target-node.session.f79683d02860a4cd end -/

end Statlib.Imported

