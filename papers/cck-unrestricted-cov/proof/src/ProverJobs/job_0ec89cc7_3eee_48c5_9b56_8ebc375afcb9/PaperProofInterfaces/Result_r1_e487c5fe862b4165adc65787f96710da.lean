import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.ProvedNodes
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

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

theorem paper_6301158a2c3c46ba91347a7aea3da575
    {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n p r : ℕ) (delta : ℝ) (u : Fin p → Support r)
    (zeta0 : Fin n → Ω → Support r) (G : ΩG → Support r)
    (hn : 0 < n) (hp : 0 < p) (hdelta : 0 ≤ delta)
    (hunit : ∀ j : Fin p, ‖u j‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (hzetaMeas : ∀ i : Fin n, Measurable (zeta0 i))
    (hzetaIndep : iIndepFun zeta0 P)
    (hcenter : ∀ i : Fin n, (∫ omega, zeta0 i omega ∂P) = 0)
    (hcov : ∀ j k : Fin r,
      (∑ i : Fin n, ∫ omega, (
        let x := EuclideanSpace.equiv (Fin r) ℝ (zeta0 i omega)
        x j * x k) ∂P) = if j = k then 1 else 0)
    (hbound : ∀ i : Fin n, ∀ᵐ omega ∂P, faceNorm u (zeta0 i omega) ≤ delta)
    (hGMeas : Measurable G)
    (hG : Measure.map (fun omega : ΩG => EuclideanSpace.equiv (Fin r) ℝ (G omega)) Q =
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (eps : ℝ) (heps : 0 ≤ eps) (gamma : ℝ → ℝ)
    (hgamma : ContDiffOn ℝ 1 gamma (Set.Ioo 0 1))
    (hgammaPos : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → 0 < gamma t)
    (hretention : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → retention gamma t ≤ 1)
    (f : Support r → ℝ) (hf : ContDiff ℝ 4 f)
    (hfBound : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∃ C : ℝ,
      ∀ x : Support r, ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (pathMean P Q zeta0 G gamma eps f)
      ((deriv (q3 gamma) t / 6) *
        pathMean P Q zeta0 G gamma eps (cubicContract f (thirdTensor P zeta0)) t +
        remainder P Q zeta0 G gamma eps f t) t
:= by
  /- @proof-region region.root.36b6f9727762 begin -/
  classical
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  have hface (j : Fin p) (x : Support r) : |inner ℝ (u j) x| ≤ faceNorm u x := by
    unfold faceNorm
    simpa only [signedNormals, Fin.addCases_left] using
      (le_ciSup (Set.finite_range (fun k : Fin (p + p) => |inner ℝ (signedNormals u k) x|)).bddAbove
        (Fin.castAdd p j))
  have hlin (v : Support r) : ∃ C : ℝ, ∀ x : Support r,
      faceNorm u x ≤ delta → |inner ℝ v x| ≤ C := by
    have hv : v ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨delta, fun x hx => (hface j x).trans hx⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨A, hA⟩ := hy
      obtain ⟨B, hB⟩ := hz
      refine ⟨A + B, fun x hx => ?_⟩
      rw [inner_add_left]
      exact (abs_add_le _ _).trans (add_le_add (hA x hx) (hB x hx))
    | smul a y _ hy =>
      obtain ⟨A, hA⟩ := hy
      refine ⟨|a| * A, fun x hx => ?_⟩
      rw [real_inner_smul_left, abs_mul]
      exact mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg a)
  choose B hB using fun j : Fin r => hlin (e j)
  have hZBound : ∀ i : Fin n, ∃ C : ℝ, ∀ᵐ omega ∂P, ‖zeta0 i omega‖ ≤ C := by
    intro i
    refine ⟨∑ j : Fin r, B j * ‖e j‖, ?_⟩
    filter_upwards [hbound i] with omega homega
    let x := zeta0 i omega
    change ‖x‖ ≤ _
    calc
      ‖x‖ = ‖∑ j : Fin r, (e.repr x).ofLp j • e j‖ := congrArg norm (e.sum_repr x).symm
      _ ≤ ∑ j : Fin r, ‖(e.repr x).ofLp j • e j‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs, OrthonormalBasis.repr_apply_apply]
        exact mul_le_mul_of_nonneg_right (hB j x homega) (norm_nonneg _)
  let S (b : Finset (Fin n)) (omega : Ω) := ∑ i : Fin n, maskedSummand zeta0 b i omega
  have hSMeas (b : Finset (Fin n)) : Measurable (S b) := by
    apply Finset.measurable_sum
    intro i _
    change Measurable (fun omega => maskedSummand zeta0 b i omega)
    by_cases hi : i ∈ b
    · simpa only [maskedSummand, if_pos hi] using hzetaMeas i
    · simp only [maskedSummand, if_neg hi]
      exact measurable_const
  choose C hC using hZBound
  have hCBound : ∀ᵐ omega ∂P, ∀ i : Fin n, ‖zeta0 i omega‖ ≤ C i := ae_all_iff.mpr hC
  have hSBound (b : Finset (Fin n)) : ∃ D : ℝ, ∀ᵐ omega ∂P, ‖S b omega‖ ≤ D := by
    refine ⟨∑ i : Fin n, max (C i) 0, ?_⟩
    filter_upwards [hCBound] with omega ho
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : i ∈ b
    · simpa [maskedSummand, hi] using (ho i).trans (le_max_left (C i) 0)
    · simpa [maskedSummand, hi] using le_max_right (C i) (0 : ℝ)
  have hf1 : ∃ C : ℝ, ∀ x : Support r, ‖fderiv ℝ f x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hfBound 1 (by decide) (by decide)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  let F (b : Finset (Fin n)) (v : ℝ) := ∫ x, f (path zeta0 G gamma eps v b x) ∂(P.prod Q)
  have hF (b : Finset (Fin n)) : HasDerivAt (F b)
      ((1 / 2 : ℝ) * (∫ x, (∑ j : Fin r, iteratedFDeriv ℝ 2 f
        (path zeta0 G gamma eps t b x) ![e j, e j]) ∂(P.prod Q)) +
        deriv gamma t * (∫ x, fderiv ℝ f (path zeta0 G gamma eps t b x) (S b x.1) ∂(P.prod Q))) t :=
    fixed_mask_gaussian_derivative_ab2ce69a P Q r (S b) G (hSMeas b) (hSBound b)
      hGMeas hG eps heps gamma hgamma f hf2 hf1 (hfBound 2 (by decide) (by decide)) t ht
  have hg : 0 < gamma t := hgammaPos t ht
  have hdg : DifferentiableAt ℝ gamma t :=
    (hgamma.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by decide)
  have hdone : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hdrho : DifferentiableAt ℝ (retention gamma) t :=
    hdone.differentiableAt.div (hdg.pow 2) (pow_ne_zero _ hg.ne')
  have hq : deriv (q3 gamma) t / 6 = -gamma t * (1 - eta gamma t) / 6 := by
    have hh : deriv (q3 gamma) t = (-1) * gamma t + (1 - t) * deriv gamma t :=
      (hdone.mul hdg.hasDerivAt).deriv
    rw [hh, eta]
    field_simp [hg.ne']
    <;> ring
  have hmain := mask_finite_derivative_00004c2e n t (retention gamma) F hdrho
    (fun b => (hF b).differentiableAt)
  simp_rw [fun b => (hF b).deriv] at hmain
  let Y := path zeta0 G gamma eps t
  let H (i : Fin n) (b : Finset (Fin n)) := deletedPath zeta0 G gamma eps t b i
  let μ (i : Fin n) := Measure.map (zeta0 i) P
  let M := P.prod Q
  let ρ := retention gamma t
  have hYMeas (b : Finset (Fin n)) : Measurable (Y b) :=
    ((hSMeas b).comp measurable_fst).const_smul (gamma t) |>.add
      ((hGMeas.comp measurable_snd).const_smul (Real.sqrt (t + eps)))
  have hS_eq (b : Finset (Fin n)) (omega : Ω) : S b omega = ∑ j ∈ b, zeta0 j omega := by
    unfold S maskedSummand
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hYins (i : Fin n) (b : Finset (Fin n)) (x : Ω × ΩG) :
      Y (insert i b) x = Y (b.erase i) x + gamma t • zeta0 i x.1 := by
    change gamma t • S (insert i b) x.1 + _ = (gamma t • S (b.erase i) x.1 + _) + _
    rw [hS_eq, hS_eq]
    have hins : insert i (b.erase i) = insert i b := by
      ext j
      by_cases hj : j = i <;> simp [Finset.mem_erase, hj]
    rw [← hins, Finset.sum_insert (by simp), smul_add]
    abel
  have hH (i : Fin n) (b : Finset (Fin n)) (x : Ω × ΩG) : H i b x = Y (b.erase i) x := by
    by_cases hi : i ∈ b
    · have he := hYins i b x
      rw [Finset.insert_eq_of_mem hi] at he
      change Y b x - gamma t • maskedSummand zeta0 b i x.1 = _
      rw [he]
      simp [maskedSummand, hi]
    · change Y b x - gamma t • maskedSummand zeta0 b i x.1 = _
      simp [maskedSummand, hi, Finset.erase_eq_of_notMem hi]
  have hCopy (i : Fin n) (b : Finset (Fin n)) (K : Support r × Support r → ℝ)
      (hK : Measurable K) :
      (∫ x : Ω × ΩG, K (H i b x, zeta0 i x.1) ∂M) =
        ∫ x : (Ω × ΩG) × Support r, K (H i b x.1, x.2) ∂(M.prod (μ i)) := by
    have hm : Measurable (H i b) := by
      convert hYMeas (b.erase i) using 1
      exact funext (hH i b)
    have he := deleted_path_copy_law_0e2d1985 P Q n r zeta0 G hzetaMeas hzetaIndep hGMeas b i
      (gamma t) (Real.sqrt (t + eps))
    dsimp only at he
    have hdel (x : Ω × ΩG) :
        gamma t • (∑ j ∈ b.erase i, zeta0 j x.1) + Real.sqrt (t + eps) • G x.2 = H i b x := by
      rw [hH, ← hS_eq]
      rfl
    simp_rw [hdel] at he
    calc
      _ = ∫ z, K z ∂(Measure.map (fun x : Ω × ΩG => (H i b x, zeta0 i x.1)) M) :=
        (integral_map (hm.prodMk ((hzetaMeas i).comp measurable_fst)).aemeasurable
          hK.aestronglyMeasurable).symm
      _ = ∫ z, K z ∂(Measure.map (fun x : (Ω × ΩG) × Support r => (H i b x.1, x.2))
          (M.prod (μ i))) := congrArg (fun ν : Measure (Support r × Support r) => ∫ z, K z ∂ν) he
      _ = _ := integral_map ((hm.comp measurable_fst).prodMk measurable_snd).aemeasurable
        hK.aestronglyMeasurable
  have hGcoord (j : Fin r) : Integrable (fun w : ΩG => (G w).ofLp j) Q := by
    have hV : Measurable (fun w : ΩG => EuclideanSpace.equiv (Fin r) ℝ (G w)) := by
      change Measurable (fun w : ΩG => (G w).ofLp)
      fun_prop
    have hMP : MeasurePreserving (fun w : ΩG => EuclideanSpace.equiv (Fin r) ℝ (G w)) Q
        (StatFoundation.RandomVariable.Gaussian.standardPi r) := ⟨hV, hG⟩
    have hEval := measurePreserving_eval
      (fun _ : Fin r => StatFoundation.RandomVariable.Gaussian.standardReal) j
    have hi : Integrable (id : ℝ → ℝ) StatFoundation.RandomVariable.Gaussian.standardReal := by
      apply memLp_one_iff_integrable.mp
      exact memLp_id_gaussianReal (μ := 0) (v := 1) 1
    exact hMP.integrable_comp_of_integrable (hEval.integrable_comp_of_integrable hi)
  have hGint : Integrable G Q := by
    have heach (j : Fin r) : Integrable (fun w : ΩG => (G w).ofLp j • e j) Q :=
      (hGcoord j).smul_const (e j)
    have hsum : Integrable (fun w : ΩG => ∑ j : Fin r, (G w).ofLp j • e j) Q :=
      integrable_finset_sum _ (fun j _ => heach j)
    convert hsum using 1
    funext w
    simpa only [e, EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun (Fin r) ℝ).sum_repr (G w)).symm
  obtain ⟨L, hL⟩ := hf1
  let D : NNReal := ⟨max L 0, le_max_right _ _⟩
  have hlip : LipschitzWith D f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hf2.differentiable (by decide))
    intro a
    change ‖fderiv ℝ f a‖ ≤ max L 0
    exact (hL a).trans (le_max_left _ _)
  have hFint (b : Finset (Fin n)) : Integrable (fun x => f (Y b x)) M := by
    obtain ⟨A, hA⟩ := hSBound b
    have hiG : Integrable (fun x : Ω × ΩG => ‖G x.2‖) M :=
      measurePreserving_snd.integrable_comp_of_integrable hGint.norm
    have hi := (integrable_const (μ := M) ((D : ℝ) * (‖gamma t‖ * A) + ‖f 0‖)).add
      (hiG.const_mul ((D : ℝ) * ‖Real.sqrt (t + eps)‖))
    refine hi.mono' (hf.continuous.measurable.comp (hYMeas b)).aestronglyMeasurable ?_
    filter_upwards [(measurePreserving_fst (μ := P) (ν := Q)).quasiMeasurePreserving.ae hA] with x hx
    have hh := hlip.norm_sub_le (Y b x) 0
    rw [sub_zero] at hh
    have hy : ‖Y b x‖ ≤ ‖gamma t‖ * A + ‖Real.sqrt (t + eps)‖ * ‖G x.2‖ := by
      change ‖gamma t • S b x.1 + Real.sqrt (t + eps) • G x.2‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl
    calc
      ‖f (Y b x)‖ ≤ ‖f (Y b x) - f 0‖ + ‖f 0‖ := by
        simpa using norm_add_le (f (Y b x) - f 0) (f 0)
      _ ≤ (D : ℝ) * ‖Y b x‖ + ‖f 0‖ := add_le_add hh le_rfl
      _ ≤ _ := by
        have hd := mul_le_mul_of_nonneg_left hy D.property
        change _ ≤ (D : ℝ) * (‖gamma t‖ * A) + ‖f 0‖ +
          ((D : ℝ) * ‖Real.sqrt (t + eps)‖) * ‖G x.2‖
        calc
          _ ≤ (D : ℝ) * (‖gamma t‖ * A + ‖Real.sqrt (t + eps)‖ * ‖G x.2‖) + ‖f 0‖ :=
            add_le_add hd le_rfl
          _ = _ := by ring
  let R (a : Support r × Support r) := f (a.1 + gamma t • a.2) - f a.1
  let U (a : Support r × Support r) := fderiv ℝ f (a.1 + gamma t • a.2) a.2
  have hdf := hf.continuous_fderiv (by decide : (4 : WithTop ℕ∞) ≠ 0)
  have hRm : Measurable R := by
    have hfc := hf.continuous
    unfold R
    fun_prop
  have hUm : Measurable U := by
    unfold U
    fun_prop
  have hRi (i : Fin n) (b : Finset (Fin n)) : F (insert i b) t - F (b.erase i) t =
      ∫ x : (Ω × ΩG) × Support r, R (H i b x.1, x.2) ∂(M.prod (μ i)) := by
    change (∫ x, f (Y (insert i b) x) ∂M) - (∫ x, f (Y (b.erase i) x) ∂M) = _
    rw [← integral_sub (hFint _) (hFint _), ← hCopy i b R hRm]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hYins, ← hH]
  have hbit (i : Fin n) (A : Finset (Fin n) → ℝ)
      (hA : ∀ b, A (insert i b) = A b) :
      maskAverage ρ (fun b => if i ∈ b then A b else 0) = ρ * maskAverage ρ A := by
    let B₁ := (Finset.univ : Finset (Finset (Fin n))).filter (fun b => i ∈ b)
    let B₀ := (Finset.univ : Finset (Finset (Fin n))).filter (fun b => i ∉ b)
    have split (V : Finset (Fin n) → ℝ) :
        (∑ b : Finset (Fin n), V b) = ∑ b ∈ B₀, (V (insert i b) + V b) := by
      have transfer : (∑ b ∈ B₁, V b) = ∑ b ∈ B₀, V (insert i b) := by
        refine Finset.sum_bij' (fun b _ => b.erase i) (fun b _ => insert i b) ?_ ?_ ?_ ?_ ?_
        · intro b hb
          simp [B₀]
        · intro b hb
          simp [B₁]
        · intro b hb
          exact Finset.insert_erase (Finset.mem_filter.mp hb).2
        · intro b hb
          exact Finset.erase_insert (Finset.mem_filter.mp hb).2
        · intro b hb
          rw [Finset.insert_erase (Finset.mem_filter.mp hb).2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => i ∈ b) V]
      change (∑ b ∈ B₁, V b) + (∑ b ∈ B₀, V b) = _
      rw [transfer, Finset.sum_add_distrib]
    let W (b : Finset (Fin n)) := ∏ j ∈ (Finset.univ.erase i), if j ∈ b then ρ else 1 - ρ
    have hw (b : Finset (Fin n)) : maskWeight ρ b = (if i ∈ b then ρ else 1 - ρ) * W b :=
      (Finset.mul_prod_erase Finset.univ (fun j => if j ∈ b then ρ else 1 - ρ) (Finset.mem_univ i)).symm
    have hW (b : Finset (Fin n)) : W (insert i b) = W b := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finset.mem_insert, (Finset.mem_erase.mp hj).1]
    unfold maskAverage
    rw [split (fun b => maskWeight ρ b * _), split (fun b => maskWeight ρ b * A b), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hnot : i ∉ b := (Finset.mem_filter.mp hb).2
    have hin : i ∈ insert i b := Finset.mem_insert.mpr (Or.inl rfl)
    simp only [hw, hW, hA, hnot, hin, if_true, if_false]
    ring
  let UI (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, U (H i b x.1, x.2) ∂(M.prod (μ i))
  have hUI (i : Fin n) (b : Finset (Fin n)) : UI i (insert i b) = UI i b := by
    unfold UI
    simp_rw [hH]
    have he : (insert i b).erase i = b.erase i := by
      ext j
      by_cases hj : j = i <;> simp [Finset.mem_erase, hj]
    rw [he]
  have hAterm (i : Fin n) (b : Finset (Fin n)) :
      (∫ x : Ω × ΩG, fderiv ℝ f (Y b x) (maskedSummand zeta0 b i x.1) ∂M) =
        if i ∈ b then UI i b else 0 := by
    by_cases hb : i ∈ b
    · rw [if_pos hb]
      unfold UI
      rw [← hCopy i b U hUm]
      apply integral_congr_ae
      filter_upwards [] with x
      have hi := hYins i b x
      rw [Finset.insert_eq_of_mem hb, ← hH] at hi
      simp [U, maskedSummand, hb, hi]
    · simp [maskedSummand, hb]
  have hMaskedInt (i : Fin n) (b : Finset (Fin n)) : Integrable
      (fun x : Ω × ΩG => fderiv ℝ f (Y b x) (maskedSummand zeta0 b i x.1)) M := by
    have hm : Measurable (fun x : Ω × ΩG => maskedSummand zeta0 b i x.1) := by
      by_cases hi : i ∈ b
      · simpa only [maskedSummand, if_pos hi] using ((hzetaMeas i).comp measurable_fst)
      · simp only [maskedSummand, if_neg hi]
        exact measurable_const
    have hm' : Measurable (fun x : Ω × ΩG => fderiv ℝ f (Y b x) (maskedSummand zeta0 b i x.1)) := by
      have hM := hdf.measurable.comp (hYMeas b)
      fun_prop
    refine Integrable.of_bound hm'.aestronglyMeasurable ((D : ℝ) * max (C i) 0) ?_
    filter_upwards [(measurePreserving_fst (μ := P) (ν := Q)).quasiMeasurePreserving.ae (hC i)] with x hx
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    apply mul_le_mul
    · exact (hL _).trans (le_max_left L 0)
    · by_cases hb : i ∈ b
      · simpa only [maskedSummand, if_pos hb] using hx.trans (le_max_left (C i) 0)
      · simp [maskedSummand, hb]
    · exact norm_nonneg _
    · exact D.property
  have hAmp : maskAverage ρ (fun b => ∫ x : Ω × ΩG, fderiv ℝ f (Y b x) (S b x.1) ∂M) =
      ρ * ∑ i : Fin n, maskAverage ρ (UI i) := by
    have hb (b : Finset (Fin n)) :
        (∫ x : Ω × ΩG, fderiv ℝ f (Y b x) (S b x.1) ∂M) =
          ∑ i : Fin n, if i ∈ b then UI i b else 0 := by
      simp_rw [S, map_sum, integral_finset_sum _ (fun i _ => hMaskedInt i b), hAterm]
    simp_rw [hb]
    calc
      _ = ∑ i : Fin n, maskAverage ρ (fun b => if i ∈ b then UI i b else 0) := by
        simp only [maskAverage, Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by simp_rw [hbit _ _ (hUI _), Finset.mul_sum]
  let g := gamma t
  let h := eta gamma t
  let α := deriv (retention gamma) t
  let β := ρ * deriv gamma t
  let lam := -g * (1 - h) / 6
  have hβ : β * g = h := by
    unfold β ρ retention g h eta
    field_simp [hg.ne']
  have hα : α * g ^ 2 = -1 - 2 * h := by
    have hd := (hdone.div (hdg.hasDerivAt.pow 2) (pow_ne_zero 2 hg.ne')).deriv
    change α = (-1 * (gamma t ^ 2) - (1 - t) * (2 * gamma t ^ (2 - 1 : ℕ) * deriv gamma t)) /
      (gamma t ^ 2) ^ 2 at hd
    rw [hd]
    unfold h eta g
    field_simp [hg.ne']
    <;> ring
  let D2 (a z : Support r) := iteratedFDeriv ℝ 2 f a ![z, z]
  let D3 (a z : Support r) := iteratedFDeriv ℝ 3 f a ![z, z, z]
  let Pure (s : ℝ) (a z : Support r) := kernelA gamma t s *
    iteratedFDeriv ℝ 4 f (a + (s * g) • z) ![z, z, z, z]
  have hTaylor (a z : Support r) :
      α * R (a, z) + β * U (a, z) =
        (β + α * g) * fderiv ℝ f a z - (1 / 2 : ℝ) * D2 a z + lam * D3 a z +
          ∫ s in (0 : ℝ)..1, Pure s a z := by
    let p (s : ℝ) := a + (s * g) • z
    let A (s : ℝ) := fderiv ℝ f (p s) z
    have hp (s : ℝ) : HasDerivAt p (g • z) s := by
      simpa [p] using (((hasDerivAt_id s).mul_const g).smul_const z).const_add a
    have hfpath (s : ℝ) : HasDerivAt (fun v => f (p v)) (g * A s) s := by
      have he := ((hf2.differentiable (by decide) (p s)).hasFDerivAt).comp_hasDerivAt s (hp s)
      simpa only [map_smul, smul_eq_mul, A] using he
    have hap (s : ℝ) : HasDerivAt A (g * D2 (p s) z) s := by
      let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Support r) ℝ (fun _ => z)
      have h1 := ((hf.differentiable_iteratedFDeriv (by decide : (1 : WithTop ℕ∞) < 4)
        (p s)).hasFDerivAt).comp_hasDerivAt s (hp s)
      have h2 := E.hasFDerivAt.comp_hasDerivAt s h1
      change HasDerivAt (fun v => iteratedFDeriv ℝ 1 f (p v) (fun _ => z))
        ((fderiv ℝ (iteratedFDeriv ℝ 1 f) (p s) (g • z)) (fun _ => z)) s at h2
      have hv : Fin.tail (![z, z] : Fin 2 → Support r) = fun _ => z := by
        funext j
        fin_cases j <;> rfl
      rw [map_smul] at h2
      simp only [iteratedFDeriv_one_apply] at h2
      unfold D2
      rw [iteratedFDeriv_succ_apply_left (n := 1) (![z, z] : Fin 2 → Support r), hv]
      exact h2
    let J (s : ℝ) := β + α * g * (1 - s)
    let T (s : ℝ) := α * f (p s) + J s * A s
    let W (s : ℝ) := -(1 / 2 : ℝ) * (2 * (1 + h - (1 + 2 * h) * s))
    have hT (s : ℝ) : HasDerivAt T (W s * D2 (p s) z) s := by
      have hj : HasDerivAt J (-(α * g)) s := by
        simpa [J] using (((hasDerivAt_id s).const_sub 1).const_mul (α * g)).const_add β
      convert ((hfpath s).const_mul α).fun_add (hj.mul (hap s)) using 1
      have hk : J s * g = W s := by
        calc
          _ = β * g + (α * g ^ 2) * (1 - s) := by unfold J; ring
          _ = _ := by rw [hβ, hα]; unfold W; ring
      rw [← hk]
      ring
    have hcont : Continuous (fun s => W s * D2 (p s) z) := by
      have hD := hf.continuous_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) ≤ 4)
      unfold W D2 p
      fun_prop
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hT s) (hcont.intervalIntegrable 0 1)
    have hpure := signed_hessian_pure_kernel_08789c0a r f hf a z g h
    have hleft : (∫ s in (0 : ℝ)..1, W s * D2 (p s) z) =
        -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1,
          (2 * (1 + h - (1 + 2 * h) * s)) * D2 (p s) z) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      unfold W
      ring
    rw [hleft] at hft
    change _ = -(1 / 2 : ℝ) * D2 a z - (g * (1 - h) / 6) * D3 a z +
      (∫ s in (0 : ℝ)..1, Pure s a z) at hpure
    rw [hpure] at hft
    simp only [T, J, A, p, one_mul, sub_self, mul_zero, add_zero, zero_mul, zero_smul] at hft
    unfold R U lam
    linarith only [hft]
  letI (i : Fin n) : IsProbabilityMeasure (μ i) := ⟨by
    change (Measure.map (zeta0 i) P) Set.univ = 1
    rw [Measure.map_apply (hzetaMeas i) MeasurableSet.univ]
    simp⟩
  let V (i : Fin n) := max (C i) 0
  have hV (i : Fin n) : ∀ᵐ z ∂μ i, ‖z‖ ≤ V i := by
    apply (ae_map_iff (hzetaMeas i).aemeasurable (by measurability :
       MeasurableSet {z : Support r | ‖z‖ ≤ V i})).mpr
    filter_upwards [hC i] with w hw
    exact hw.trans (le_max_left _ _)
  have hHMeas (i : Fin n) (b : Finset (Fin n)) : Measurable (H i b) := by
    simpa only [show H i b = Y (b.erase i) from funext (hH i b)] using hYMeas (b.erase i)
  let M₁ (i : Fin n) := M.prod (μ i)
  let M₂ (i : Fin n) := M.prod ((μ i).prod (μ i))
  have hV₁ (i : Fin n) : ∀ᵐ x : (Ω × ΩG) × Support r ∂M₁ i, ‖x.2‖ ≤ V i :=
    (measurePreserving_snd (μ := M) (ν := μ i)).quasiMeasurePreserving.ae (hV i)
  have hV₂ (i : Fin n) : ∀ᵐ x : (Ω × ΩG) × (Support r × Support r) ∂M₂ i,
      ‖x.2.1‖ ≤ V i ∧ ‖x.2.2‖ ≤ V i := by
    refine (measurePreserving_snd (μ := M) (ν := (μ i).prod (μ i))).quasiMeasurePreserving.ae
      (p := fun x : Support r × Support r => ‖x.1‖ ≤ V i ∧ ‖x.2‖ ≤ V i) ?_
    filter_upwards [(measurePreserving_fst (μ := μ i) (ν := μ i)).quasiMeasurePreserving.ae (hV i),
      (measurePreserving_snd (μ := μ i) (ν := μ i)).quasiMeasurePreserving.ae (hV i)] with x hx hy
    exact ⟨hx, hy⟩
  have hDD (k : ℕ) (hk : k ≤ 4) : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hk)
  choose J hJ using hfBound
  have hBoundD (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (a : Support r)
      (v : Fin k → Support r) (W : ℝ) (hW : ∀ l, ‖v l‖ ≤ W) :
      ‖iteratedFDeriv ℝ k f a v‖ ≤ max (J k hk hk') 0 * W ^ k := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [← show (∏ _ : Fin k, W) = W ^ k by simp [Finset.prod_const]]
    apply mul_le_mul
    · exact (hJ k hk hk' a).trans (le_max_left _ _)
    · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hW j)
    · positivity
    · exact le_max_right _ _
  have hIntD {X : Type _} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
      (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (a : X → Support r) (v : X → Fin k → Support r)
      (ha : Measurable a) (hv : Measurable v) (W : ℝ) (hW : ∀ᵐ x ∂ν, ∀ j, ‖v x j‖ ≤ W) :
      Integrable (fun x => iteratedFDeriv ℝ k f (a x) (v x)) ν := by
    have hc : Continuous (fun y : Support r × (Fin k → Support r) =>
        iteratedFDeriv ℝ k f y.1 y.2) := by
      have hd := hDD k hk'
      fun_prop
    have hm : Measurable (fun x => iteratedFDeriv ℝ k f (a x) (v x)) :=
      hc.measurable.comp (ha.prodMk hv)
    refine Integrable.of_bound hm.aestronglyMeasurable (max (J k hk hk') 0 * W ^ k) ?_
    filter_upwards [hW] with x hx
    exact hBoundD k hk hk' (a x) (v x) W hx
  have hInt2 (i : Fin n) (a : Ω × ΩG → Support r) (ha : Measurable a) :
      Integrable (fun x : (Ω × ΩG) × Support r => D2 (a x.1) x.2) (M₁ i) := by
    unfold D2
    refine hIntD (X := (Ω × ΩG) × Support r) (M₁ i) 2 (by decide) (by decide)
      (fun x => a x.1) (fun x => ![x.2, x.2]) (ha.comp measurable_fst) ?_ (V i) ?_
    · apply measurable_pi_lambda
      intro j
      fin_cases j <;> exact measurable_snd
    · filter_upwards [hV₁ i] with x hx j
      fin_cases j <;> exact hx
  have hInt3 (i : Fin n) (a : Ω × ΩG → Support r) (ha : Measurable a) :
      Integrable (fun x : (Ω × ΩG) × Support r => D3 (a x.1) x.2) (M₁ i) := by
    unfold D3
    refine hIntD (X := (Ω × ΩG) × Support r) (M₁ i) 3 (by decide) (by decide)
      (fun x => a x.1) (fun x => ![x.2, x.2, x.2]) (ha.comp measurable_fst) ?_ (V i) ?_
    · apply measurable_pi_lambda
      intro j
      fin_cases j <;> exact measurable_snd
    · filter_upwards [hV₁ i] with x hx j
      fin_cases j <;> exact hx
  have hZBound' (i : Fin n) : ∃ A : ℝ, ∀ᵐ x ∂P, ‖zeta0 i x‖ ≤ A := ⟨C i, hC i⟩
  have hMom := copy_moment_contractions_43212b65 P n r zeta0 hzetaMeas hZBound' hcov
  let Tr (b : Finset (Fin n)) := ∫ x : Ω × ΩG,
    (∑ j : Fin r, iteratedFDeriv ℝ 2 f (Y b x) ![e j, e j]) ∂M
  let TY (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, D2 (Y b x.1) x.2 ∂M₁ i
  let CY (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, D3 (Y b x.1) x.2 ∂M₁ i
  have hTr (b : Finset (Fin n)) : Tr b = ∑ i : Fin n, TY i b := by
    have hi (i : Fin n) := hInt2 i (Y b) (hYMeas b)
    unfold Tr TY M₁
    simp_rw [fun i => integral_prod (fun x : (Ω × ΩG) × Support r => D2 (Y b x.1) x.2) (hi i)]
    rw [← integral_finset_sum _ (fun i _ => (hi i).integral_prod_left)]
    apply integral_congr_ae
    filter_upwards [] with x
    exact ((hMom.1 (iteratedFDeriv ℝ 2 f (Y b x))).1).symm
  have hCY (b : Finset (Fin n)) :
      (∫ x : Ω × ΩG, cubicContract f (thirdTensor P zeta0) (Y b x) ∂M) =
        ∑ i : Fin n, CY i b := by
    have hi (i : Fin n) := hInt3 i (Y b) (hYMeas b)
    unfold CY M₁
    simp_rw [fun i => integral_prod (fun x : (Ω × ΩG) × Support r => D3 (Y b x.1) x.2) (hi i)]
    rw [← integral_finset_sum _ (fun i _ => (hi i).integral_prod_left)]
    apply integral_congr_ae
    filter_upwards [] with x
    exact ((hMom.2.1 (iteratedFDeriv ℝ 3 f (Y b x))).1).symm
  have hCenterMu (i : Fin n) : (∫ z, z ∂μ i) = 0 := by
    calc
      _ = ∫ w, zeta0 i w ∂P :=
        integral_map (hzetaMeas i).aemeasurable measurable_id.aestronglyMeasurable
      _ = _ := hcenter i
  have hVecInt (i : Fin n) : Integrable (fun z : Support r => z) (μ i) :=
    Integrable.of_bound measurable_id.aestronglyMeasurable (V i) (hV i)
  let Lin (i : Fin n) (b : Finset (Fin n)) (x : (Ω × ΩG) × Support r) :=
    fderiv ℝ f (H i b x.1) x.2
  have hLinInt (i : Fin n) (b : Finset (Fin n)) : Integrable (Lin i b) (M₁ i) := by
    have hm : Measurable (Lin i b) := by
      have hh : Measurable (fun x : (Ω × ΩG) × Support r => fderiv ℝ f (H i b x.1)) :=
        hdf.measurable.comp ((hHMeas i b).comp measurable_fst)
      unfold Lin
      fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable ((D : ℝ) * V i) ?_
    filter_upwards [hV₁ i] with x hx
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hL _).trans (le_max_left _ _)) hx (norm_nonneg _) D.property)
  have hLinZero (i : Fin n) (b : Finset (Fin n)) : (∫ x, Lin i b x ∂M₁ i) = 0 := by
    rw [show (∫ x, Lin i b x ∂M₁ i) = ∫ x : Ω × ΩG, ∫ z : Support r,
      fderiv ℝ f (H i b x) z ∂μ i ∂M from integral_prod _ (hLinInt i b)]
    simp_rw [fun x : Ω × ΩG => (fderiv ℝ f (H i b x)).integral_comp_comm (hVecInt i),
      hCenterMu, map_zero, integral_zero]
  let I : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  letI : IsProbabilityMeasure I := ⟨by
    unfold I
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    simp⟩
  have hKInt {X : Type _} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
      (K : ℝ → ℝ) (hK : Continuous K)
      (a : ℝ × X → Support r) (ha : Measurable a)
      (v : X → Fin 4 → Support r) (hv : Measurable v)
      (W : ℝ) (hW : ∀ᵐ x ∂ν, ∀ j, ‖v x j‖ ≤ W) :
      Integrable (fun y : ℝ × X => K y.1 * iteratedFDeriv ℝ 4 f (a y) (v y.2)) (I.prod ν) := by
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
      (s := Set.Icc (0 : ℝ) 1)
    have hc : Continuous (fun y : Support r × (Fin 4 → Support r) =>
        iteratedFDeriv ℝ 4 f y.1 y.2) := by
      have hd := hDD 4 (by decide)
      fun_prop
    have hm : Measurable (fun y : ℝ × X => K y.1 * iteratedFDeriv ℝ 4 f (a y) (v y.2)) :=
      (hK.measurable.comp measurable_fst).mul (hc.measurable.comp (ha.prodMk (hv.comp measurable_snd)))
    have hs : ∀ᵐ y : ℝ × X ∂I.prod ν, y.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      (measurePreserving_fst (μ := I) (ν := ν)).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioc)
    have hw : ∀ᵐ y : ℝ × X ∂I.prod ν, ∀ j, ‖v y.2 j‖ ≤ W :=
      (measurePreserving_snd (μ := I) (ν := ν)).quasiMeasurePreserving.ae hW
    refine Integrable.of_bound hm.aestronglyMeasurable (max A 0 * (max (J 4 (by decide) (by decide)) 0 * W ^ 4)) ?_
    filter_upwards [hs, hw] with y hy hw'
    rw [norm_mul]
    exact mul_le_mul ((hA y.1 ⟨hy.1.le, hy.2⟩).trans (le_max_left _ _))
      (hBoundD 4 (by decide) (by decide) (a y) (v y.2) W hw') (norm_nonneg _) (le_max_right _ _)
  have hKA : Continuous (kernelA gamma t) := by unfold kernelA; fun_prop
  let P₁ (i : Fin n) (b : Finset (Fin n)) (s : ℝ) (x : (Ω × ΩG) × Support r) :=
    Pure s (H i b x.1) x.2
  have hP₁ (i : Fin n) (b : Finset (Fin n)) : Integrable
      (Function.uncurry (P₁ i b)) (I.prod (M₁ i)) := by
    have ha : Measurable (fun y : ℝ × ((Ω × ΩG) × Support r) =>
        H i b y.2.1 + (y.1 * g) • y.2.2) := by
      have hh := hHMeas i b
      fun_prop
    change Integrable (fun y : ℝ × ((Ω × ΩG) × Support r) =>
      kernelA gamma t y.1 * iteratedFDeriv ℝ 4 f (H i b y.2.1 + (y.1 * g) • y.2.2)
        ![y.2.2, y.2.2, y.2.2, y.2.2]) (I.prod (M₁ i))
    refine hKInt (M₁ i) (kernelA gamma t) hKA _ ha
      (fun x => ![x.2, x.2, x.2, x.2]) ?_ (V i) ?_
    · apply measurable_pi_lambda
      intro j
      fin_cases j <;> exact measurable_snd
    · filter_upwards [hV₁ i] with x hx j
      fin_cases j <;> exact hx
  have hP₁int (i : Fin n) (b : Finset (Fin n)) : Integrable
      (fun x => ∫ s in (0 : ℝ)..1, P₁ i b s x) (M₁ i) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hP₁ i b).integral_prod_right
  have hP₁swap (i : Fin n) (b : Finset (Fin n)) :
      (∫ x, (∫ s in (0 : ℝ)..1, P₁ i b s x) ∂M₁ i) =
        ∫ s in (0 : ℝ)..1, ∫ x, P₁ i b s x ∂M₁ i := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integral_integral_swap (hP₁ i b)).symm
  let RI (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, R (H i b x.1, x.2) ∂M₁ i
  let TH (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, D2 (H i b x.1) x.2 ∂M₁ i
  let CH (i : Fin n) (b : Finset (Fin n)) :=
    ∫ x : (Ω × ΩG) × Support r, D3 (H i b x.1) x.2 ∂M₁ i
  let PI (i : Fin n) (b : Finset (Fin n)) :=
    ∫ s in (0 : ℝ)..1, ∫ x, P₁ i b s x ∂M₁ i
  have hTaylorInt (i : Fin n) (b : Finset (Fin n)) :
      α * RI i b + β * UI i b = -(1 / 2 : ℝ) * TH i b + lam * CH i b + PI i b := by
    let pr (x : (Ω × ΩG) × Support r) := (H i b x.1, x.2)
    have hm : Measurable pr := ((hHMeas i b).comp measurable_fst).prodMk measurable_snd
    have hr : Integrable (fun x => R (pr x)) (M₁ i) := by
      refine Integrable.of_bound (hRm.comp hm).aestronglyMeasurable ((D : ℝ) * (‖g‖ * V i)) ?_
      filter_upwards [hV₁ i] with x hx
      have hi := hlip.norm_sub_le (H i b x.1 + g • x.2) (H i b x.1)
      rw [add_sub_cancel_left, norm_smul] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) D.property)
    have hu : Integrable (fun x => U (pr x)) (M₁ i) := by
      refine Integrable.of_bound (hUm.comp hm).aestronglyMeasurable ((D : ℝ) * V i) ?_
      filter_upwards [hV₁ i] with x hx
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hL _).trans (le_max_left _ _)) hx (norm_nonneg _) D.property)
    have hlin := (hLinInt i b).const_mul (β + α * g)
    have hth := (hInt2 i (H i b) (hHMeas i b)).const_mul (-(1 / 2 : ℝ))
    have hch := (hInt3 i (H i b) (hHMeas i b)).const_mul lam
    have he : (∫ x, (α * R (pr x) + β * U (pr x)) ∂M₁ i) =
        ∫ x, ((β + α * g) * Lin i b x + (-(1 / 2 : ℝ)) * D2 (H i b x.1) x.2 +
          lam * D3 (H i b x.1) x.2 + (∫ s in (0 : ℝ)..1, P₁ i b s x)) ∂M₁ i := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hh := hTaylor (H i b x.1) x.2
      simpa only [sub_eq_add_neg, neg_mul] using hh
    have hsum1 := integral_add ((hlin.add hth).add hch) (hP₁int i b)
    have hsum2 := integral_add (hlin.add hth) hch
    simp only [Pi.add_apply] at hsum1 hsum2
    rw [integral_add (hr.const_mul α) (hu.const_mul β), hsum1, hsum2,
      integral_add hlin hth, hP₁swap, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hLinZero, mul_zero, zero_add] at he
    exact he
  let X₂ := (Ω × ΩG) × (Support r × Support r)
  let base (i : Fin n) (b : Finset (Fin n)) (s : ℝ) (x : X₂) :=
    H i b x.1 + (s * g) • x.2.1
  let aA (x : X₂) : Fin 4 → Support r := ![x.2.1, x.2.1, x.2.1, x.2.1]
  let aB (x : X₂) : Fin 4 → Support r := ![x.2.2, x.2.2, x.2.1, x.2.1]
  let aC (x : X₂) : Fin 4 → Support r := ![x.2.2, x.2.2, x.2.2, x.2.1]
  have haMeas : Measurable aA ∧ Measurable aB ∧ Measurable aC := by
    have h1 : Measurable (fun x : X₂ => x.2.1) := measurable_fst.comp measurable_snd
    have h2 : Measurable (fun x : X₂ => x.2.2) := measurable_snd.comp measurable_snd
    refine ⟨?_, ?_, ?_⟩ <;> apply measurable_pi_lambda <;> intro j <;> fin_cases j <;>
      first | exact h1 | exact h2
  have hab (i : Fin n) : (∀ᵐ x ∂M₂ i, ∀ j, ‖aA x j‖ ≤ V i) ∧
      (∀ᵐ x ∂M₂ i, ∀ j, ‖aB x j‖ ≤ V i) ∧ (∀ᵐ x ∂M₂ i, ∀ j, ‖aC x j‖ ≤ V i) := by
    refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [hV₂ i] with x hx j <;> fin_cases j <;>
      first | exact hx.1 | exact hx.2
  let kern (i : Fin n) (b : Finset (Fin n)) (K : ℝ → ℝ) (a : X₂ → Fin 4 → Support r)
      (s : ℝ) (x : X₂) := K s * iteratedFDeriv ℝ 4 f (base i b s x) (a x)
  have hKjoint (i : Fin n) (b : Finset (Fin n)) (K : ℝ → ℝ) (hK : Continuous K)
      (a : X₂ → Fin 4 → Support r) (ha : Measurable a) (hab : ∀ᵐ x ∂M₂ i, ∀ j, ‖a x j‖ ≤ V i) :
      Integrable (Function.uncurry (kern i b K a)) (I.prod (M₂ i)) := by
    have hb : Measurable (fun y : ℝ × X₂ => base i b y.1 y.2) := by
      have hh := hHMeas i b
      unfold base X₂
      fun_prop
    exact hKInt (M₂ i) K hK _ hb a ha (V i) hab
  have hKslice (i : Fin n) (b : Finset (Fin n)) (K : ℝ → ℝ)
      (a : X₂ → Fin 4 → Support r) (ha : Measurable a) (hab : ∀ᵐ x ∂M₂ i, ∀ j, ‖a x j‖ ≤ V i)
      (s : ℝ) : Integrable (kern i b K a s) (M₂ i) := by
    have hb : Measurable (base i b s) := by
      have hh := hHMeas i b
      unfold base X₂
      fun_prop
    exact (hIntD (M₂ i) 4 (by decide) (by decide) _ a hb ha (V i) hab).const_mul (K s)
  let KA := kernelA gamma t
  let KB := kernelB t
  let KC : ℝ → ℝ := fun _ => kernelC gamma t
  have hKB : Continuous KB := by unfold KB kernelB; fun_prop
  have hKC : Continuous KC := continuous_const
  have hProj (i : Fin n) : MeasurePreserving (fun x : X₂ => (x.1, x.2.1)) (M₂ i) (M₁ i) :=
    (measurePreserving_fst (μ := M₁ i) (ν := μ i)).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc M (μ i) (μ i)))
  have hPureLift (i : Fin n) (b : Finset (Fin n)) (s : ℝ) :
      (∫ x, P₁ i b s x ∂M₁ i) = ∫ x, kern i b KA aA s x ∂M₂ i := by
    have hv : Measurable (fun x : (Ω × ΩG) × Support r => ![x.2, x.2, x.2, x.2]) := by
      apply measurable_pi_lambda
      intro j
      fin_cases j <;> exact measurable_snd
    have hb : Measurable (fun x : (Ω × ΩG) × Support r => H i b x.1 + (s * g) • x.2) := by
      have hh := hHMeas i b
      fun_prop
    have hi : Integrable (P₁ i b s) (M₁ i) := by
      refine (hIntD (M₁ i) 4 (by decide) (by decide) _ _ hb hv (V i) ?_).const_mul (KA s)
      filter_upwards [hV₁ i] with x hx j
      fin_cases j <;> exact hx
    have hm := hProj i
    have ha : AEStronglyMeasurable (P₁ i b s) (Measure.map (fun x : X₂ => (x.1, x.2.1)) (M₂ i)) := by
      rw [hm.map_eq]
      exact hi.aestronglyMeasurable
    calc
      _ = ∫ x, P₁ i b s x ∂(Measure.map (fun x : X₂ => (x.1, x.2.1)) (M₂ i)) := by rw [hm.map_eq]
      _ = _ := integral_map hm.aemeasurable ha
  let Mix (i : Fin n) (b : Finset (Fin n)) (s : ℝ) (x : X₂) :=
    kern i b KB aB s x + kern i b KC aC s x
  let MI (i : Fin n) (b : Finset (Fin n)) := ∫ s in (0 : ℝ)..1, ∫ x, Mix i b s x ∂M₂ i
  have hRestore (i : Fin n) :
      maskAverage ρ (fun b => (1 / 2 : ℝ) * (TY i b - TH i b) + lam * (CH i b - CY i b)) =
        maskAverage ρ (MI i) := by
    have hR := restoration_mixed_kernels_aefd3ca4 P Q n r zeta0 G hzetaMeas hzetaIndep hZBound'
      hGMeas i (hcenter i) t g (Real.sqrt (t + eps)) h ht hg (hretention t ht) f hf
      (fun k hk hk' => ⟨J k (by omega) hk', hJ k (by omega) hk'⟩)
    change maskAverage ρ (fun b => ∫ x : (Ω × ΩG) × Support r,
      ((1 / 2 : ℝ) * (D2 (Y b x.1) x.2 - D2 (H i b x.1) x.2) +
        lam * (D3 (H i b x.1) x.2 - D3 (Y b x.1) x.2)) ∂M₁ i) =
      ∫ s in (0 : ℝ)..1, maskAverage ρ (fun b => ∫ x : X₂,
        fourthContract f (base i b s x) x.2.1 x.2.2 0 (KB s) (KC s) ∂M₂ i) at hR
    have hleft (b : Finset (Fin n)) :
        (∫ x : (Ω × ΩG) × Support r,
          ((1 / 2 : ℝ) * (D2 (Y b x.1) x.2 - D2 (H i b x.1) x.2) +
            lam * (D3 (H i b x.1) x.2 - D3 (Y b x.1) x.2)) ∂M₁ i) =
          (1 / 2 : ℝ) * (TY i b - TH i b) + lam * (CH i b - CY i b) := by
      have hy2 := hInt2 i (Y b) (hYMeas b)
      have hh2 := hInt2 i (H i b) (hHMeas i b)
      have hh3 := hInt3 i (H i b) (hHMeas i b)
      have hy3 := hInt3 i (Y b) (hYMeas b)
      have hi2 := (hy2.sub hh2).const_mul (1 / 2 : ℝ)
      have hi3 := (hh3.sub hy3).const_mul lam
      have he := integral_add hi2 hi3
      simp only [Pi.sub_apply] at he
      rw [he, integral_const_mul, integral_const_mul, integral_sub hy2 hh2, integral_sub hh3 hy3]
    have hfour (s : ℝ) (b : Finset (Fin n)) (x : X₂) :
        fourthContract f (base i b s x) x.2.1 x.2.2 0 (KB s) (KC s) = Mix i b s x := by
      simp only [fourthContract, zero_mul, zero_add, Mix, kern, aB, aC]
    simp_rw [hleft, hfour] at hR
    have hin (b : Finset (Fin n)) : IntervalIntegrable (fun s => ∫ x, Mix i b s x ∂M₂ i) volume 0 1 := by
      have h1 := hKjoint i b KB hKB aB haMeas.2.1 (hab i).2.1
      have h2 := hKjoint i b KC hKC aC haMeas.2.2 (hab i).2.2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (h1.add h2).integral_prod_left
    rw [hR]
    unfold maskAverage MI
    rw [intervalIntegral.integral_finset_sum (fun b _ => (hin b).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
  let WI (i : Fin n) (b : Finset (Fin n)) (s : ℝ) := ∫ x : X₂,
    fourthContract f (base i b s x) x.2.1 x.2.2 (KA s) (KB s) (KC s) ∂M₂ i
  have hWI (i : Fin n) (b : Finset (Fin n)) (s : ℝ) : WI i b s =
      (∫ x, P₁ i b s x ∂M₁ i) + (∫ x, Mix i b s x ∂M₂ i) := by
    have h1 := hKslice i b KA aA haMeas.1 (hab i).1 s
    have h2 := hKslice i b KB aB haMeas.2.1 (hab i).2.1 s
    have h3 := hKslice i b KC aC haMeas.2.2 (hab i).2.2 s
    have he (x : X₂) : fourthContract f (base i b s x) x.2.1 x.2.2 (KA s) (KB s) (KC s) =
        kern i b KA aA s x + Mix i b s x := by
      unfold fourthContract Mix kern aA aB aC
      ring
    unfold WI
    simp_rw [he]
    have hm : Integrable (Mix i b s) (M₂ i) := h2.add h3
    rw [integral_add h1 hm, hPureLift]
  have hPIint (i : Fin n) (b : Finset (Fin n)) : IntervalIntegrable
      (fun s => ∫ x, P₁ i b s x ∂M₁ i) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (hP₁ i b).integral_prod_left
  have hMIint (i : Fin n) (b : Finset (Fin n)) : IntervalIntegrable
      (fun s => ∫ x, Mix i b s x ∂M₂ i) volume 0 1 := by
    have h1 := hKjoint i b KB hKB aB haMeas.2.1 (hab i).2.1
    have h2 := hKjoint i b KC hKC aC haMeas.2.2 (hab i).2.2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (h1.add h2).integral_prod_left
  have hWIint (i : Fin n) (b : Finset (Fin n)) : IntervalIntegrable (WI i b) volume 0 1 := by
    have he : WI i b = fun s => (∫ x, P₁ i b s x ∂M₁ i) + (∫ x, Mix i b s x ∂M₂ i) := funext (hWI i b)
    rw [he]
    exact (hPIint i b).add (hMIint i b)
  have hWItot (i : Fin n) (b : Finset (Fin n)) :
      (∫ s in (0 : ℝ)..1, WI i b s) = PI i b + MI i b := by
    simp_rw [hWI]
    exact intervalIntegral.integral_add (hPIint i b) (hMIint i b)
  have hRem : remainder P Q zeta0 G gamma eps f t =
      ∑ i : Fin n, maskAverage ρ (fun b => PI i b + MI i b) := by
    change (∫ s in (0 : ℝ)..1, ∑ i : Fin n, ∑ b : Finset (Fin n), maskWeight ρ b * WI i b s) = _
    have hi (i : Fin n) : IntervalIntegrable (fun s => ∑ b : Finset (Fin n), maskWeight ρ b * WI i b s)
        volume 0 1 := by
      have he : (fun s => ∑ b : Finset (Fin n), maskWeight ρ b * WI i b s) =
          ∑ b : Finset (Fin n), fun s => maskWeight ρ b * WI i b s := by
        funext s
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum Finset.univ (fun b _ => (hWIint i b).const_mul _)
    rw [intervalIntegral.integral_finset_sum (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun b _ => (hWIint i b).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul, hWItot]
    rfl
  have hAvgAdd (A B : Finset (Fin n) → ℝ) :
      maskAverage ρ (fun b => A b + B b) = maskAverage ρ A + maskAverage ρ B := by
    simp only [maskAverage, mul_add, Finset.sum_add_distrib]
  have hAvgMul (c : ℝ) (A : Finset (Fin n) → ℝ) :
      maskAverage ρ (fun b => c * A b) = c * maskAverage ρ A := by
    simp only [maskAverage, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hAvgSum (A : Fin n → Finset (Fin n) → ℝ) :
      maskAverage ρ (fun b => ∑ i : Fin n, A i b) = ∑ i : Fin n, maskAverage ρ (A i) := by
    simp only [maskAverage, Finset.mul_sum]
    exact Finset.sum_comm
  have hCubic : pathMean P Q zeta0 G gamma eps (cubicContract f (thirdTensor P zeta0)) t =
      ∑ i : Fin n, maskAverage ρ (CY i) := by
    change maskAverage ρ (fun b => ∫ x, cubicContract f (thirdTensor P zeta0) (Y b x) ∂M) = _
    simp_rw [hCY]
    exact hAvgSum CY
  have hSplit (i : Fin n) : maskAverage ρ
      (fun b => (1 / 2 : ℝ) * TY i b + (α * RI i b + β * UI i b)) =
      lam * maskAverage ρ (CY i) + maskAverage ρ (fun b => PI i b + MI i b) := by
    have he (b : Finset (Fin n)) : (1 / 2 : ℝ) * TY i b + (α * RI i b + β * UI i b) =
        lam * CY i b + ((1 / 2 : ℝ) * (TY i b - TH i b) + lam * (CH i b - CY i b)) + PI i b := by
      rw [hTaylorInt]
      ring
    simp_rw [he]
    rw [hAvgAdd, hAvgAdd, hRestore, hAvgMul, hAvgAdd]
    ring
  have hScalar :
      (maskAverage ρ (fun b => (1 / 2 : ℝ) * Tr b +
        deriv gamma t * (∫ x : Ω × ΩG, fderiv ℝ f (Y b x) (S b x.1) ∂M)) +
        α * (∑ i : Fin n, maskAverage ρ (fun b => F (insert i b) t - F (b.erase i) t))) =
        (deriv (q3 gamma) t / 6) * pathMean P Q zeta0 G gamma eps (cubicContract f (thirdTensor P zeta0)) t +
          remainder P Q zeta0 G gamma eps f t := by
    have hRet (i : Fin n) (b : Finset (Fin n)) : F (insert i b) t - F (b.erase i) t = RI i b := hRi i b
    rw [hq, hCubic, hRem, Finset.mul_sum Finset.univ (fun i => maskAverage ρ (CY i)),
      ← Finset.sum_add_distrib]
    change _ = ∑ i : Fin n, (lam * maskAverage ρ (CY i) + maskAverage ρ (fun b => PI i b + MI i b))
    simp_rw [← hSplit, hRet]
    rw [hAvgAdd, hAvgMul, hAvgMul, hAmp]
    rw [show maskAverage ρ Tr = ∑ i : Fin n, maskAverage ρ (TY i) from
      (congrArg (maskAverage ρ) (funext hTr)).trans (hAvgSum TY)]
    simp_rw [hAvgAdd, hAvgMul]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold β
    ring
  convert hmain using 1
  exact hScalar.symm
  /- @proof-region region.root.36b6f9727762 end -/

end

end Statlib.Imported

