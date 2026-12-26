import Lean
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Vocabulary
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Base

namespace PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem deterministic_huber_hessian_uniform_bound_a57981a8 : ∀ (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (betaStar : Fin d → ℝ)
    (tau r c_l : ℝ) (htau : 0 < tau) (hr : 0 < r) (hcl : 0 < c_l)
    (hgram : ∀ v : Fin d → ℝ,
      c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
        dotProduct v ((empiricalGram n x).mulVec v))
    (htrunc : 2 * maxL2Norm x * r < tau),
    ∀ β : Fin d → ℝ, ell2Norm (β - betaStar) ≤ r →
      lambdaMin (huberHessian n x y tau β) ≥
        (1 - (2 * maxL2Norm x * r / tau) ^ 2) * c_l
          - (maxL2Norm x) ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i : Fin n,
                if |resid (y i) (x i) betaStar| > tau / 2 then (1 : ℝ) else 0) := by
  /- @proof-region region.target-node.session.eeb223559f2c9be9 begin -/
  intro n d hn hd x y betaStar tau r cl htau hr hcl hGram htrunc beta hbeta
  classical
  let M : ℝ := maxL2Norm x
  let beta0 : Fin d → ℝ := beta - betaStar
  let Z : Fin n → ℝ := fun i =>
    if |resid (y i) (x i) betaStar| > tau / 2 then (1 : ℝ) else 0
  have h_l2 : ∀ {m : ℕ} (v : Fin m → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq v = ∑ j : Fin m, v j ^ 2 := by
    intro m v
    simp [Statlib.HighDim.Vocabulary.l2NormSq]
  have h_l2_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ), 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v
    rw [h_l2]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  have h_cauchy : ∀ {m : ℕ} (a b : Fin m → ℝ),
      (dotProduct a b) ^ 2 ≤
        Statlib.HighDim.Vocabulary.l2NormSq a * Statlib.HighDim.Vocabulary.l2NormSq b := by
    intro m a b
    rw [h_l2, h_l2]
    simpa [dotProduct] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) a b)
  have hrow : ∀ i : Fin n, ell2Norm (x i) ≤ M := by
    intro i
    dsimp [M, maxL2Norm]
    rw [dif_pos ⟨i⟩]
    exact Finset.le_sup' (f := fun i : Fin n => ell2Norm (x i)) (Finset.mem_univ i)
  have hM_nonneg : 0 ≤ M := by
    have h := hrow ⟨0, hn⟩
    exact le_trans (by dsimp [ell2Norm]; positivity) h
  have hrowSq : ∀ i : Fin n, Statlib.HighDim.Vocabulary.l2NormSq (x i) ≤ M ^ 2 := by
    intro i
    have h0 : 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq (x i) := h_l2_nonneg _
    have h1 : ell2Norm (x i) ≤ M := hrow i
    dsimp [ell2Norm] at h1
    calc
      Statlib.HighDim.Vocabulary.l2NormSq (x i)
          = (Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq (x i))) ^ 2 := by
              rw [Real.sq_sqrt h0]
      _ ≤ M ^ 2 := by nlinarith [Real.sqrt_nonneg (Statlib.HighDim.Vocabulary.l2NormSq (x i)), h1, hM_nonneg]
  have hbetaSq : Statlib.HighDim.Vocabulary.l2NormSq beta0 ≤ r ^ 2 := by
    have h0 : 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq beta0 := h_l2_nonneg _
    have h1 : ell2Norm beta0 ≤ r := hbeta
    dsimp [ell2Norm] at h1
    calc
      Statlib.HighDim.Vocabulary.l2NormSq beta0
          = (Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq beta0)) ^ 2 := by
              rw [Real.sq_sqrt h0]
      _ ≤ r ^ 2 := by nlinarith [Real.sqrt_nonneg (Statlib.HighDim.Vocabulary.l2NormSq beta0), h1, hr.le]
  have hquad_gen : ∀ (w : Fin n → ℝ) (u : Fin d → ℝ),
      dotProduct u
          (Matrix.mulVec (fun j k => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k * w i) u) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct (x i) u) ^ 2 * w i := by
    intro w u
    let f : Fin d → Fin d → Fin n → ℝ := fun j k i =>
      (n : ℝ)⁻¹ * (x i j * u j) * (x i k * u k) * w i
    have hstep1 :
        dotProduct u
            (Matrix.mulVec (fun j k => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k * w i) u) =
          ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, f j k i := by
      simp only [dotProduct, Matrix.mulVec, f, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hstep2 :
        (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, f j k i) =
          ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, f j k i := by
      calc
        (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, f j k i)
            = ∑ j : Fin d, ∑ i : Fin n, ∑ k : Fin d, f j k i := by
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, f j k i := by
                rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin d, ∑ k : Fin d, f j k i) =
          (n : ℝ)⁻¹ * (dotProduct (x i) u) ^ 2 * w i := by
      intro i
      simp only [f, dotProduct, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc
      dotProduct u
          (Matrix.mulVec (fun j k => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k * w i) u)
          = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, f j k i := hstep1
      _ = ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, f j k i := hstep2
      _ = ∑ i : Fin n, (n : ℝ)⁻¹ * (dotProduct (x i) u) ^ 2 * w i := by
            apply Finset.sum_congr rfl
            intro i _
            exact hinner i
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct (x i) u) ^ 2 * w i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hgram_quad : ∀ u : Fin d → ℝ,
      dotProduct u ((empiricalGram n x).mulVec u) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct (x i) u) ^ 2 := by
    intro u
    have h := hquad_gen (fun _ : Fin n => (1 : ℝ)) u
    simpa [empiricalGram] using h
  have hH_quad : ∀ u : Fin d → ℝ,
      dotProduct u ((huberHessian n x y tau beta).mulVec u) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct (x i) u) ^ 2 *
          (if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0) := by
    intro u
    exact hquad_gen (fun i : Fin n =>
      if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0) u
  let I : Fin n → ℝ := fun i =>
    if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0
  let J : Fin n → ℝ := fun i =>
    if |dotProduct (x i) beta0| > tau / 2 then (1 : ℝ) else 0
  let c : ℝ := (2 * M * r / tau) ^ 2
  let avgZ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Z i
  have hinv_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hZ_01 : ∀ i : Fin n, 0 ≤ Z i ∧ Z i ≤ 1 := by
    intro i
    dsimp [Z]
    split <;> norm_num
  have hJ_01 : ∀ i : Fin n, 0 ≤ J i ∧ J i ≤ 1 := by
    intro i
    dsimp [J]
    split <;> norm_num
  have hresid_eq : ∀ i : Fin n,
      y i - dotProduct (x i) beta =
        resid (y i) (x i) betaStar - dotProduct (x i) beta0 := by
    intro i
    have hdot_beta0 : dotProduct (x i) beta0 =
        dotProduct (x i) beta - dotProduct (x i) betaStar := by
      dsimp [beta0, dotProduct]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change x i j * (beta j - betaStar j) = x i j * beta j - x i j * betaStar j
      ring
    rw [hdot_beta0]
    dsimp [resid]
    ring
  have hI_ge : ∀ i : Fin n, 1 - Z i - J i ≤ I i := by
    intro i
    by_cases hIle : |y i - dotProduct (x i) beta| ≤ tau
    · have hIeq : I i = 1 := by
        dsimp [I]
        rw [if_pos hIle]
      rw [hIeq]
      have hZ := hZ_01 i
      have hJ := hJ_01 i
      linarith
    · have hIgt : tau < |y i - dotProduct (x i) beta| := lt_of_not_ge hIle
      have hIeq : I i = 0 := by
        dsimp [I]
        rw [if_neg hIle]
      rw [hIeq]
      have hZorJ :
          |resid (y i) (x i) betaStar| > tau / 2 ∨
            |dotProduct (x i) beta0| > tau / 2 := by
        by_contra hneg
        push_neg at hneg
        have htri :
            |resid (y i) (x i) betaStar - dotProduct (x i) beta0| ≤
              |resid (y i) (x i) betaStar| + |dotProduct (x i) beta0| := by
          calc
            |resid (y i) (x i) betaStar - dotProduct (x i) beta0|
                = |resid (y i) (x i) betaStar + (-(dotProduct (x i) beta0))| := by
                    rw [sub_eq_add_neg]
            _ ≤ |resid (y i) (x i) betaStar| + |-(dotProduct (x i) beta0)| :=
                    abs_add_le _ _
            _ = |resid (y i) (x i) betaStar| + |dotProduct (x i) beta0| := by
                    rw [abs_neg]
        have hle : |y i - dotProduct (x i) beta| ≤ tau := by
          rw [hresid_eq i]
          linarith
        linarith
      have hZJ : 1 ≤ Z i + J i := by
        rcases hZorJ with hZgt | hJgt
        · have hZeq : Z i = 1 := by
            dsimp [Z]
            rw [if_pos hZgt]
          have hJnonneg := (hJ_01 i).1
          linarith
        · have hJeq : J i = 1 := by
            dsimp [J]
            rw [if_pos hJgt]
          have hZnonneg := (hZ_01 i).1
          linarith
      linarith
  have hdot_beta_sq : ∀ i : Fin n,
      (dotProduct (x i) beta0) ^ 2 ≤ M ^ 2 * r ^ 2 := by
    intro i
    calc
      (dotProduct (x i) beta0) ^ 2
          ≤ Statlib.HighDim.Vocabulary.l2NormSq (x i) *
              Statlib.HighDim.Vocabulary.l2NormSq beta0 := h_cauchy _ _
      _ ≤ M ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq beta0 :=
            mul_le_mul_of_nonneg_right (hrowSq i) (h_l2_nonneg beta0)
      _ ≤ M ^ 2 * r ^ 2 :=
            mul_le_mul_of_nonneg_left hbetaSq (sq_nonneg M)
  have hdot_beta_abs : ∀ i : Fin n,
      |dotProduct (x i) beta0| ≤ M * r := by
    intro i
    have hmr : 0 ≤ M * r := mul_nonneg hM_nonneg hr.le
    have hsq : |dotProduct (x i) beta0| ^ 2 ≤ (M * r) ^ 2 := by
      rw [sq_abs]
      calc
        (dotProduct (x i) beta0) ^ 2 ≤ M ^ 2 * r ^ 2 := hdot_beta_sq i
        _ = (M * r) ^ 2 := by ring
    exact (sq_le_sq₀ (abs_nonneg _) hmr).mp hsq
  have hJ_le : ∀ i : Fin n, J i ≤ c := by
    intro i
    dsimp [J, c]
    split
    · rename_i hgt
      have hMRgt : tau / 2 < M * r := lt_of_lt_of_le hgt (hdot_beta_abs i)
      have htau_lt : tau < 2 * M * r := by linarith
      have hratio : 1 ≤ 2 * M * r / tau := by
        rw [le_div_iff₀ htau]
        simpa using htau_lt.le
      nlinarith [sq_nonneg (2 * M * r / tau - 1)]
    · exact sq_nonneg (2 * M * r / tau)
  have hdot_u_sq : ∀ (u : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq u = 1 →
        ∀ i : Fin n, (dotProduct (x i) u) ^ 2 ≤ M ^ 2 := by
    intro u hu1 i
    calc
      (dotProduct (x i) u) ^ 2
          ≤ Statlib.HighDim.Vocabulary.l2NormSq (x i) *
              Statlib.HighDim.Vocabulary.l2NormSq u := h_cauchy _ _
      _ = Statlib.HighDim.Vocabulary.l2NormSq (x i) := by rw [hu1, mul_one]
      _ ≤ M ^ 2 := hrowSq i
  have halpha_nonneg : 0 ≤ 1 - c := by
    dsimp [c]
    have hnonneg : 0 ≤ 2 * M * r / tau := by positivity
    have hlt : 2 * M * r / tau < 1 := by
      rw [div_lt_iff₀ htau]
      simpa [M] using htrunc
    have hmul : 0 ≤ (2 * M * r / tau) * (1 - 2 * M * r / tau) :=
      mul_nonneg hnonneg (sub_nonneg.mpr hlt.le)
    nlinarith
  have hpoint : ∀ (u : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq u = 1 →
        (1 - c) * cl - M ^ 2 * avgZ ≤
          dotProduct u ((huberHessian n x y tau beta).mulVec u) := by
    intro u hu1
    let g : Fin n → ℝ := fun i => (dotProduct (x i) u) ^ 2
    have hg_nonneg : ∀ i : Fin n, 0 ≤ g i := by
      intro i
      exact sq_nonneg _
    have hterm : ∀ i : Fin n,
        g i * (1 - Z i - J i) ≤ g i * I i := by
      intro i
      exact mul_le_mul_of_nonneg_left (hI_ge i) (hg_nonneg i)
    have hsum1 :
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * (1 - Z i - J i) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, g i * I i :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hterm i)) hinv_nonneg
    have hH_eq :
        dotProduct u ((huberHessian n x y tau beta).mulVec u) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, g i * I i := by
      simpa [g, I] using hH_quad u
    let G : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, g i
    have hgram_eq :
        dotProduct u ((empiricalGram n x).mulVec u) = G := by
      dsimp [G, g]
      exact hgram_quad u
    have hA_le :
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * Z i ≤ M ^ 2 * avgZ := by
      have hsumA :
          ∑ i : Fin n, g i * Z i ≤ ∑ i : Fin n, M ^ 2 * Z i := by
        apply Finset.sum_le_sum
        intro i _
        have hgM : g i ≤ M ^ 2 := by
          dsimp [g]
          exact hdot_u_sq u hu1 i
        exact mul_le_mul_of_nonneg_right hgM (hZ_01 i).1
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * Z i
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, M ^ 2 * Z i :=
                mul_le_mul_of_nonneg_left hsumA hinv_nonneg
        _ = M ^ 2 * avgZ := by
                dsimp [avgZ]
                rw [← Finset.mul_sum]
                ring
    have hB_le :
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * J i ≤ c * G := by
      have hsumB :
          ∑ i : Fin n, g i * J i ≤ ∑ i : Fin n, g i * c := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hJ_le i) (hg_nonneg i)
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * J i
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, g i * c :=
                mul_le_mul_of_nonneg_left hsumB hinv_nonneg
        _ = c * G := by
                dsimp [G]
                rw [← Finset.sum_mul]
                ring
    have h_expand :
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * (1 - Z i - J i) =
          G - (n : ℝ)⁻¹ * ∑ i : Fin n, g i * Z i -
            (n : ℝ)⁻¹ * ∑ i : Fin n, g i * J i := by
      have hsum_expand :
          ∑ i : Fin n, g i * (1 - Z i - J i) =
            ∑ i : Fin n, g i - ∑ i : Fin n, g i * Z i -
              ∑ i : Fin n, g i * J i := by
        calc
          ∑ i : Fin n, g i * (1 - Z i - J i)
              = ∑ i : Fin n, (g i - g i * Z i - g i * J i) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
          _ = ∑ i : Fin n, (g i - g i * Z i) - ∑ i : Fin n, g i * J i := by
                  rw [Finset.sum_sub_distrib]
          _ = (∑ i : Fin n, g i - ∑ i : Fin n, g i * Z i) -
                ∑ i : Fin n, g i * J i := by
                  rw [Finset.sum_sub_distrib]
      dsimp [G]
      rw [hsum_expand]
      ring
    have hlow : G - (n : ℝ)⁻¹ * ∑ i : Fin n, g i * Z i -
        (n : ℝ)⁻¹ * ∑ i : Fin n, g i * J i ≤
          dotProduct u ((huberHessian n x y tau beta).mulVec u) := by
      rw [hH_eq, ← h_expand]
      exact hsum1
    have hlow2 :
        G - M ^ 2 * avgZ - c * G ≤
          dotProduct u ((huberHessian n x y tau beta).mulVec u) := by
      linarith [hlow, hA_le, hB_le]
    have hlow3 :
        (1 - c) * G - M ^ 2 * avgZ ≤
          dotProduct u ((huberHessian n x y tau beta).mulVec u) := by
      calc
        (1 - c) * G - M ^ 2 * avgZ = G - M ^ 2 * avgZ - c * G := by ring
        _ ≤ dotProduct u ((huberHessian n x y tau beta).mulVec u) := hlow2
    have hclG : cl ≤ G := by
      have hg := hGram u
      rw [hu1, mul_one] at hg
      rwa [hgram_eq] at hg
    have hmono : (1 - c) * cl ≤ (1 - c) * G :=
      mul_le_mul_of_nonneg_left hclG halpha_nonneg
    linarith [hmono, hlow3]
  let Hm : Matrix (Fin d) (Fin d) ℝ := huberHessian n x y tau beta
  let u0 : Fin d → ℝ := fun j => if j = (⟨0, hd⟩ : Fin d) then 1 else 0
  have hu0 : Statlib.HighDim.Vocabulary.l2NormSq u0 = 1 := by
    rw [h_l2]
    dsimp [u0]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  let Sset : Set ℝ := {x : ℝ |
    ∃ u : Fin d → ℝ,
      Statlib.HighDim.Vocabulary.l2NormSq u = 1 ∧
        x = dotProduct u (Hm.mulVec u)}
  have hnonempty : Sset.Nonempty := by
    exact ⟨dotProduct u0 (Hm.mulVec u0), u0, hu0, rfl⟩
  have hlower : ∀ b ∈ Sset,
      (1 - c) * cl - M ^ 2 * avgZ ≤ b := by
    intro b hb
    rcases hb with ⟨u, hu1, rfl⟩
    exact hpoint u hu1
  have hfin : (1 - c) * cl - M ^ 2 * avgZ ≤ lambdaMin Hm := by
    dsimp [lambdaMin]
    exact le_csInf hnonempty hlower
  simpa [Hm, c, M, avgZ, Z] using hfin
  /- @proof-region region.target-node.session.eeb223559f2c9be9 end -/

end Statlib.Imported

