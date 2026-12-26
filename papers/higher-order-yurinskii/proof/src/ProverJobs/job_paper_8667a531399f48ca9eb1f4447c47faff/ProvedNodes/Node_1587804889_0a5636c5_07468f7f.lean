import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_1069030486_8be4657e_11b2ad88
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_1381958102_ecaf4975_48782711
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_2053342955_2cf7bdef_21c3fbdd
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_4095921530_eb2c68de_334469f0

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff




open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem lindeberg_index_correction_0a5636c5 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i))
    (hYmeas : ∀ i : Fin n, Measurable (Y i))
    (hIndep : iIndepFun (fun (i : Fin n) (ω : Ω) => (X i ω, Y i ω)) μ)
    (m k : ℕ) (hm : m ≤ k)
    (gamma : ℝ) (hgammaPos : 0 < gamma) (hgammaLe : gamma ≤ 1)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma)
    (hMonomial : ∀ (i : Fin n) (a : Fin d → ℕ), yurinskiiDegree a ≤ k →
      Integrable (fun ω : Ω => yurinskiiMonomial a (X i ω)) μ ∧
      Integrable (fun ω : Ω => yurinskiiMonomial a (Y i ω)) μ)
    (hMixed : ∀ (i : Fin n) (b : ℕ), b ≤ k →
      Integrable (fun ω : Ω => yurinskiiNormTwo (X i ω) ^ b *
        Real.rpow (yurinskiiNormP p (X i ω)) gamma) μ ∧
      Integrable (fun ω : Ω => yurinskiiNormTwo (Y i ω) ^ b *
        Real.rpow (yurinskiiNormP p (Y i ω)) gamma) μ)
    (hHomogeneous : ∀ a : Fin d → ℕ, 1 ≤ yurinskiiDegree a → yurinskiiDegree a ≤ m →
      ∃ muX muY : ℝ, ∀ i : Fin n,
        yurinskiiMoment μ (X i) a = muX ∧ yurinskiiMoment μ (Y i) a = muY)
    (kOrder : ℕ → ℕ) (hOrder : ∀ ell : ℕ, m < ell → ell ≤ k → kOrder ell ≤ m),
    let f : (Fin d → ℝ) → ℝ := yurinskiiSmooth A p eta sigma
    let axis : Fin d → (Fin d → ℝ) := fun j => Pi.single j (1 : ℝ)
    let coordLine : (Fin d → ℝ) → Fin d → ℝ → (Fin d → ℝ) :=
      fun x j t => x + t • axis j
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
      (List.ofFn (fun j : Fin d => j)).foldr
        (fun (j : Fin d) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => F (coordLine x j t)) 0) f
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let P (r i : Fin n) := { perm : Equiv.Perm (Fin n) // perm r = i }
    let joint (r i : Fin n) : Measure (Ω × P r i) :=
      μ.prod ((Nat.card (P r i) : ℝ≥0∞)⁻¹ • Measure.count)
    let W (r : Fin n) (perm : Equiv.Perm (Fin n)) (ω : Ω) : Fin d → ℝ :=
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (perm s) ω) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (perm s) ω)
    let M (r i : Fin n) (h : (Fin d → ℝ) → ℝ) : ℝ :=
      ∫ z : Ω × P r i, h (W r z.2.val z.1) ∂(joint r i)
    (1 / (n : ℝ) ^ (2 : ℕ)) *
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ∑ ell ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d ell,
          (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) *
            (M r i (D a) - M r j (D a))) ≤
      yurinskiiGamma μ X Y p m k kOrder gamma eta (1 / sigma) := by
  /- @proof-region region.target-node.session.7ac20fb261ab57e6 begin -/
  classical
  intro Ω _ μ _ n d hn hd X Y hXmeas hYmeas hIndep m k hm gamma hgammaPos hgammaLe
    A hA p hp eta sigma heta hsigma hMonomial hMixed hHomogeneous kOrder hOrder
  intro f axis coordLine D P joint W M
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let T (r i j : Fin n) (ell : ℕ) : ℝ :=
    ∑ a ∈ yurinskiiMultiIndices d ell,
      (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) *
        (M r i (D a) - M r j (D a))
  let K (i : Fin n) (ell : ℕ) : ℝ :=
    (2 * (1 / sigma)) ^ (ell + kOrder ell) / Real.rpow eta gamma *
      Real.sqrt (∑ a ∈ yurinskiiMultiIndices d ell,
        (yurinskiiDeltaMoment μ X Y a i) ^ (2 : ℕ) / (yurinskiiMultiFactorial a : ℝ))
  let β (ell : ℕ) (i : Fin n) := yurinskiiBeta μ X Y p (kOrder ell) gamma i
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hdeg {a : Fin d → ℕ} {ell : ℕ} (ha : a ∈ yurinskiiMultiIndices d ell) :
      yurinskiiDegree a = ell := (Finset.mem_filter.mp ha).2
  have hlow (r : Fin n) (ell : ℕ) (h1 : 1 ≤ ell) (he : ell ≤ m) :
      ∑ i : Fin n, ∑ j : Fin n, T r i j ell = 0 := by
    have hswap (i j : Fin n) : T r i j ell = -T r j i ell := by
      unfold T
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have e := hdeg ha
      obtain ⟨x, y, heq⟩ := hHomogeneous a (e.symm ▸ h1) (e.symm ▸ he)
      unfold yurinskiiDeltaMoment
      rw [(heq i).1, (heq i).2, (heq j).1, (heq j).2]
      ring
    have heq : (∑ i : Fin n, ∑ j : Fin n, T r i j ell) =
        -(∑ i : Fin n, ∑ j : Fin n, T r i j ell) := by
      calc
        _ = ∑ i : Fin n, ∑ j : Fin n, -T r j i ell := by
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hswap i j))
        _ = -(∑ j : Fin n, ∑ i : Fin n, T r j i ell) := by
          simp only [Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
    linarith
  letI (r i : Fin n) : MeasurableSpace (P r i) := by
    change MeasurableSpace {q : Equiv.Perm (Fin n) // q r = i}
    infer_instance
  letI (r i : Fin n) : Fintype (P r i) := by
    change Fintype {q : Equiv.Perm (Fin n) // q r = i}
    infer_instance
  letI (r i : Fin n) : MeasurableSingletonClass (P r i) := by
    change MeasurableSingletonClass {q : Equiv.Perm (Fin n) // q r = i}
    infer_instance
  let ν (r i : Fin n) : Measure (P r i) := (Nat.card (P r i) : ℝ≥0∞)⁻¹ • Measure.count
  letI (r i : Fin n) : IsFiniteMeasure (ν r i) := by
    have hcard : Nat.card (P r i) ≠ 0 := by
      letI : Nonempty (P r i) := ⟨⟨Equiv.swap r i, Equiv.swap_apply_left r i⟩⟩
      exact Nat.ne_of_gt Nat.card_pos
    constructor
    change ((Nat.card (P r i) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (P r i))) Set.univ < ⊤
    rw [Measure.smul_apply]
    have hc : (Measure.count : Measure (P r i)) Set.univ ≠ ⊤ := by
      rw [← show (↑(Finset.univ : Finset (P r i)) : Set (P r i)) = Set.univ from by simp,
        Measure.count_apply_finset]
      simp
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hcard)) hc)
  letI (r i : Fin n) : IsFiniteMeasure (joint r i) :=
    inferInstanceAs (IsFiniteMeasure (μ.prod (ν r i)))
  have hsections (r i : Fin n) (G : Ω × P r i → ℝ)
      (hG : ∀ q, Measurable (fun ω => G (ω,q)))
      (hI : ∀ q, Integrable (fun ω => G (ω,q)) μ) : Integrable G (joint r i) := by
    have hmeas : Measurable G := measurable_from_prod_countable_left hG
    change Integrable G (μ.prod (ν r i))
    exact (integrable_prod_iff' hmeas.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall hI, Integrable.of_finite⟩
  have hsections_zero (r i : Fin n) (G : Ω × P r i → ℝ)
      (hG : Integrable G (joint r i))
      (h0 : ∀ q, (∫ ω, G (ω,q) ∂μ) = 0) : (∫ z, G z ∂joint r i) = 0 := by
    change (∫ z, G z ∂μ.prod (ν r i)) = 0
    rw [integral_prod_symm _ hG]
    simp only [h0, integral_zero]
  obtain ⟨_, _, hDsmooth, _, hDer, hAgree, hBound⟩ :=
    gaussian_cutoff_jet_eb2c68de d hd A hA p hp eta sigma heta hsigma
  have hD (a : Fin d → ℕ) : ContDiff ℝ 1 (D a) := by
    have eq := hAgree a
    change _ = D a at eq
    rw [← eq]
    exact (hDsmooth a).of_le (by simp)
  have hcoord (a : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ) :
      fderiv ℝ (D a) x (Pi.single j (1 : ℝ)) = D (a + Pi.single j (1 : ℕ)) x := by
    let e : Fin d → ℝ := Pi.single j 1
    have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
    have hd' := ((hD a).differentiable (by simp) x).hasFDerivAt
    have hd'' : HasFDerivAt (D a) (fderiv ℝ (D a) x) (x + (0 : ℝ) • e) := by simpa using hd'
    have ea := congrArg (fun F : (Fin d → ℝ) → ℝ => fun t : ℝ => F (x + t • e)) (hAgree a)
    have eb := congrFun (hAgree (a + Pi.single j (1 : ℕ))) x
    change _ = (fun t : ℝ => D a (x + t • e)) at ea
    change _ = D (a + Pi.single j (1 : ℕ)) x at eb
    have hh : HasDerivAt (fun t : ℝ => D a (x + t • e)) (D (a + Pi.single j (1 : ℕ)) x) 0 := by
      rw [← ea, ← eb]
      exact hDer a j x
    exact (hd''.comp_hasDerivAt 0 hl).unique hh
  let C (a : Fin d → ℕ) : ℝ := (sigma ^ yurinskiiDegree a)⁻¹ * Real.sqrt (yurinskiiMultiFactorial a : ℝ)
  have hDB (a : Fin d → ℕ) (x : Fin d → ℝ) : |D a x| ≤ C a := by
    have eq := congrFun (hAgree a) x
    change _ = D a x at eq
    rw [← eq]
    exact hBound a x
  have hWa (r : Fin n) (q : Equiv.Perm (Fin n)) : Measurable (W r q) := by
    unfold W
    fun_prop (disch := first | apply hXmeas | apply hYmeas)
  have hW (r i : Fin n) : Measurable (fun z : Ω × P r i => W r z.2.val z.1) :=
    measurable_from_prod_countable_left (fun q => hWa r q.val)
  have hDI (a : Fin d → ℕ) (r i : Fin n) :
      Integrable (fun z : Ω × P r i => D a (W r z.2.val z.1)) (joint r i) :=
    Integrable.of_bound (((hD a).continuous.measurable.comp (hW r i)).aestronglyMeasurable)
      (C a) (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hDB a (W r z.2.val z.1)))
  let φ (b : ℕ) (q : Fin d → ℝ) : ℝ := yurinskiiNormTwo q ^ b *
    Real.rpow (yurinskiiNormP p q) gamma / Real.sqrt (b.factorial : ℝ)
  have hNormP (q : Fin d → ℝ) : 0 ≤ yurinskiiNormP p q := by
    unfold yurinskiiNormP
    split
    · positivity
    · apply Real.rpow_nonneg
      exact Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hφ0 (b : ℕ) (q : Fin d → ℝ) : 0 ≤ φ b q := by
    unfold φ yurinskiiNormTwo
    exact div_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.rpow_nonneg (hNormP q) _)) (Real.sqrt_nonneg _)
  have hφm (b : ℕ) : Measurable (φ b) := by
    have hr (s : ℝ) (hs : 0 ≤ s) : Measurable (fun x : ℝ => Real.rpow x s) :=
      (Real.continuous_rpow_const hs).measurable
    have hP : Measurable (yurinskiiNormP (d := d) p) := by
      change Measurable (fun q : Fin d → ℝ => yurinskiiNormP p q)
      by_cases he : p = ⊤
      · simpa only [yurinskiiNormP, if_pos he] using (show Measurable (fun q : Fin d → ℝ => ‖q‖) from by fun_prop)
      · simp only [yurinskiiNormP, if_neg he]
        exact (hr _ (by positivity)).comp (Finset.measurable_sum _ (fun j _ =>
          (hr _ ENNReal.toReal_nonneg).comp ((measurable_pi_apply j).abs)))
    have hTwo : Measurable (yurinskiiNormTwo (d := d)) := by
      unfold yurinskiiNormTwo
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).pow_const _))
    exact ((hTwo.pow_const b).mul ((hr gamma hgammaPos.le).comp hP)).div_const _
  have hφI (b : ℕ) (hb : b ≤ k) (i : Fin n) :
      Integrable (fun ω => φ b (X i ω)) μ ∧ Integrable (fun ω => φ b (Y i ω)) μ :=
    ⟨(hMixed i b hb).1.div_const _, (hMixed i b hb).2.div_const _⟩
  have hβ (ell : ℕ) (i : Fin n) : β ell i = ∫ ω,
      (φ (kOrder ell) (X i ω) + φ (kOrder ell) (Y i ω)) ∂μ := by
    unfold β yurinskiiBeta φ
    simp_rw [← add_div]
    rw [integral_div]
    ring
  have hβ0 (ell : ℕ) (i : Fin n) : 0 ≤ β ell i := by
    rw [hβ]
    exact integral_nonneg (fun ω => add_nonneg (hφ0 _ _) (hφ0 _ _))
  have hK0 (i : Fin n) (ell : ℕ) : 0 ≤ K i ell := by
    unfold K
    exact mul_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg heta.le _)) (Real.sqrt_nonneg _)
  have hzero (q : Fin d → ℝ) : yurinskiiMonomial (0 : Fin d → ℕ) q = 1 := by
    simp [yurinskiiMonomial]
  have hfac0 : yurinskiiMultiFactorial (0 : Fin d → ℕ) = 1 := by
    simp [yurinskiiMultiFactorial]
  have hidx0 : yurinskiiMultiIndices d 0 = {0} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      have heq := hdeg ha
      ext j
      have hj : a j ≤ yurinskiiDegree a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have : a j = 0 := by omega
      exact this
    · rintro rfl
      unfold yurinskiiMultiIndices
      refine Finset.mem_filter.mpr ⟨?_, by simp [yurinskiiDegree]⟩
      exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩
  have hpair (i j : Fin n) (ell : ℕ) (he : ell ∈ Finset.Icc (m+1) k) :
      (1 / (n : ℝ)) * (∑ r : Fin n, T r i j ell) ≤
        K i ell * ((β ell i + β ell j) / 2) := by
    by_cases hij : i = j
    · subst j
      simp only [T, sub_self, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (hK0 i ell) (div_nonneg (add_nonneg (hβ0 ell i) (hβ0 ell i)) (by norm_num))
    let b := kOrder ell
    have hell := Finset.mem_Icc.mp he
    have hbm : b ≤ m := hOrder ell (by omega) hell.2
    have hbk : b ≤ k := hbm.trans hm
    let c (a : ↥(yurinskiiMultiIndices d ell)) := yurinskiiDeltaMoment μ X Y a.val i
    let L (v : ℕ) (x q : Fin d → ℝ) : ℝ :=
      ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d v,
        c a * yurinskiiMonomial u q * D (a.val + u) x /
          ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))
    let F (x : Fin d → ℝ) : ℝ := ∑ a ∈ yurinskiiMultiIndices d ell,
      (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * D a x
    have hL0 (x q : Fin d → ℝ) : L 0 x q = F x := by
      unfold L F
      simp only [hidx0, Finset.sum_singleton, hzero, hfac0, Nat.cast_one, mul_one, add_zero]
      rw [← Finset.sum_attach (yurinskiiMultiIndices d ell) (fun a =>
        (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * D a x)]
      apply Finset.sum_congr rfl
      intro a _
      unfold c
      ring
    obtain ⟨s, hs, hTaylor⟩ := shared_taylor_segment_2cf7bdef d hd D hD hcoord ell b c
    let R (x q : Fin d → ℝ) := L b (x + (s (x,q)).val • q) q - L b x q
    have hExp (x q : Fin d → ℝ) : F (x + q) - F x = (∑ v ∈ Finset.Icc 1 b, L v x q) + R x q := by
      rw [← hL0 (x+q) q, ← hL0 x q]
      exact hTaylor x q
    have hR (x q : Fin d → ℝ) : |R x q| ≤ K i ell * φ b q := by
      let t := (s (x,q)).val
      have H := hermite_increment_bound_8be4657e d hd A hA p hp eta sigma heta hsigma
        gamma hgammaPos hgammaLe ell b c x q t (s (x,q)).property
      dsimp only at H
      have hell0 : ell ≠ 0 := by omega
      rw [if_neg hell0] at H
      have hR' : R x q = ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
          (c a * yurinskiiMonomial u q /
            ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))) *
            (D (a.val + u) (x + t • q) - D (a.val + u) x) := by
        unfold R L
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [hR']
      convert H using 1
      unfold K
      rw [← Finset.sum_attach (yurinskiiMultiIndices d ell) (fun a =>
        (yurinskiiDeltaMoment μ X Y a i) ^ (2 : ℕ) / (yurinskiiMultiFactorial a : ℝ))]
      change (2 * (1 / sigma)) ^ (ell+b) / Real.rpow eta gamma * _ * φ b q = _
      rw [show 2 * (1 / sigma) = 2 / sigma by ring, div_pow]
      unfold φ c
      ring
    let B (r : Fin n) (perm : P r i) (ω : Ω) : Fin d → ℝ :=
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r ∧ perm.val s ≠ j), X (perm.val s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s ∧ perm.val s ≠ j), Y (perm.val s) ω)
    let UV (r : Fin n) (perm : P r i) (ω : Ω) : (Fin d → ℝ) × (Fin d → ℝ) :=
      if perm.val.symm j < r then (X i ω, X j ω) else (Y i ω, Y j ω)
    obtain ⟨hcoup, havg⟩ := permutation_transposition_ecaf4975 μ n d hn hd X Y hXmeas hYmeas hIndep i j hij
    let G (r : Fin n) (z : Ω × P r i) := φ b (UV r z.2 z.1).1 + φ b (UV r z.2 z.1).2
    have hGI (r : Fin n) : Integrable (G r) (joint r i) := by
      apply hsections
      · intro q
        by_cases h : q.val.symm j < r
        · simpa only [G, UV, if_pos h] using ((hφm b).comp (hXmeas i)).add ((hφm b).comp (hXmeas j))
        · simpa only [G, UV, if_neg h] using ((hφm b).comp (hYmeas i)).add ((hφm b).comp (hYmeas j))
      · intro q
        by_cases h : q.val.symm j < r
        · simpa only [G, UV, if_pos h] using (hφI b hbk i).1.add (hφI b hbk j).1
        · simpa only [G, UV, if_neg h] using (hφI b hbk i).2.add (hφI b hbk j).2
    have hGavg : (1 / (n : ℝ)) * ∑ r : Fin n, (∫ z, G r z ∂joint r i) =
        (β ell i + β ell j) / 2 := by
      rw [havg (φ b) (hφm b) (hφI b hbk i).1 (hφI b hbk j).1 (hφI b hbk i).2 (hφI b hbk j).2]
      rw [hβ, hβ]
      change _ = ((∫ ω, φ b (X i ω) + φ b (Y i ω) ∂μ) +
        (∫ ω, φ b (X j ω) + φ b (Y j ω) ∂μ)) / 2
      have e : (∫ ω, φ b (X i ω) + φ b (Y i ω) + φ b (X j ω) + φ b (Y j ω) ∂μ) =
          (∫ ω, φ b (X i ω) + φ b (Y i ω) ∂μ) + (∫ ω, φ b (X j ω) + φ b (Y j ω) ∂μ) := by
        calc
          _ = ∫ ω, (φ b (X i ω) + φ b (Y i ω)) + (φ b (X j ω) + φ b (Y j ω)) ∂μ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun ω => by ring)
          _ = _ := integral_add ((hφI b hbk i).1.add (hφI b hbk i).2) ((hφI b hbk j).1.add (hφI b hbk j).2)
      rw [e]
      ring
    have hslot (r : Fin n) : T r i j ell ≤ K i ell * (∫ z, G r z ∂joint r i) := by
      let x (z : Ω × P r i) := B r z.2 z.1
      let u (z : Ω × P r i) := (UV r z.2 z.1).1
      let v (z : Ω × P r i) := (UV r z.2 z.1).2
      have hxS (q : P r i) : Measurable (B r q) := by
        unfold B
        fun_prop (disch := first | apply hXmeas | apply hYmeas)
      have huvS (q : P r i) : Measurable (UV r q) := by
        by_cases h : q.val.symm j < r
        · simpa only [UV, if_pos h] using (hXmeas i).prodMk (hXmeas j)
        · simpa only [UV, if_neg h] using (hYmeas i).prodMk (hYmeas j)
      have hx : Measurable x := measurable_from_prod_countable_left hxS
      have hu : Measurable u := measurable_from_prod_countable_left (fun q => (huvS q).fst)
      have hv : Measurable v := measurable_from_prod_countable_left (fun q => (huvS q).snd)
      have hV : ∀ z : Ω × P r i, x z + v z = W r z.2.val z.1 := fun z => (hcoup r).1 z.2 z.1
      have hU (a : Fin d → ℕ) : IdentDistrib
          (fun z => D a (x z + u z)) (fun z : Ω × P r j => D a (W r z.2.val z.1))
          (joint r i) (joint r j) :=
        (hcoup r).2.1.comp (hD a).continuous.measurable
      have hFI (r l : Fin n) : Integrable (fun z : Ω × P r l => F (W r z.2.val z.1)) (joint r l) :=
        integrable_finset_sum _ (fun a _ => (hDI a r l).const_mul _)
      have hFM (r l : Fin n) : M r l F = ∑ a ∈ yurinskiiMultiIndices d ell,
          (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * M r l (D a) := by
        unfold M F
        rw [integral_finset_sum _ (fun a _ => (hDI a r l).const_mul
          (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)))]
        simp only [integral_const_mul]
      have hFm : Measurable F := Finset.measurable_sum _ (fun a _ =>
        ((hD a).continuous.measurable).const_mul _)
      have hFU : IdentDistrib (fun z => F (x z + u z))
          (fun z : Ω × P r j => F (W r z.2.val z.1)) (joint r i) (joint r j) :=
        (hcoup r).2.1.comp hFm
      have hTI : Integrable (fun z => F (x z + v z) - F (x z + u z)) (joint r i) := by
        have hiV : Integrable (fun z => F (x z + v z)) (joint r i) := by
          simp only [hV]
          exact hFI r i
        exact hiV.sub (hFU.integrable_iff.mpr (hFI r j))
      have hT : T r i j ell = ∫ z, (F (x z + v z) - F (x z + u z)) ∂joint r i := by
        have hiV : Integrable (fun z => F (x z + v z)) (joint r i) := by
          simp only [hV]
          exact hFI r i
        rw [integral_sub hiV (hFU.integrable_iff.mpr (hFI r j)), hFU.integral_eq]
        simp only [hV]
        change T r i j ell = M r i F - M r j F
        rw [hFM, hFM, ← Finset.sum_sub_distrib]
        unfold T
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hmono (w : Fin d → ℕ) : Measurable (yurinskiiMonomial w) := by
        unfold yurinskiiMonomial
        exact Finset.measurable_prod _ (fun j _ => (measurable_pi_apply j).pow_const _)
      let H (a : ↥(yurinskiiMultiIndices d ell)) (w : Fin d → ℕ) (z : Ω × P r i) :=
        (c a / ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial w : ℝ))) *
          ((yurinskiiMonomial w (v z) - yurinskiiMonomial w (u z)) * D (a.val + w) (x z))
      have hH (a : ↥(yurinskiiMultiIndices d ell)) (w : Fin d → ℕ)
          (hw1 : 1 ≤ yurinskiiDegree w) (hwm : yurinskiiDegree w ≤ m) :
          Integrable (H a w) (joint r i) ∧ (∫ z, H a w z ∂joint r i) = 0 := by
        let ψ (z : (Fin d → ℝ) × (Fin d → ℝ)) := yurinskiiMonomial w z.2 - yurinskiiMonomial w z.1
        have hψ : Measurable ψ := ((hmono w).comp measurable_snd).sub ((hmono w).comp measurable_fst)
        have hDmeas := (hD (a.val + w)).continuous.measurable
        have hψI (q : P r i) : Integrable (ψ ∘ UV r q) μ := by
          have h := hwm.trans hm
          by_cases hq : q.val.symm j < r
          · simpa only [Function.comp_def, ψ, UV, if_pos hq] using (hMonomial j w h).1.sub (hMonomial i w h).1
          · simpa only [Function.comp_def, ψ, UV, if_neg hq] using (hMonomial j w h).2.sub (hMonomial i w h).2
        have hψ0 (q : P r i) : (∫ ω, (ψ ∘ UV r q) ω ∂μ) = 0 := by
          obtain ⟨cx, cy, hc⟩ := hHomogeneous w hw1 hwm
          have h := hwm.trans hm
          by_cases hq : q.val.symm j < r
          · simp only [Function.comp_def, ψ, UV, if_pos hq]
            rw [integral_sub (hMonomial j w h).1 (hMonomial i w h).1]
            change yurinskiiMoment μ (X j) w - yurinskiiMoment μ (X i) w = 0
            rw [(hc j).1, (hc i).1, sub_self]
          · simp only [Function.comp_def, ψ, UV, if_neg hq]
            rw [integral_sub (hMonomial j w h).2 (hMonomial i w h).2]
            change yurinskiiMoment μ (Y j) w - yurinskiiMoment μ (Y i) w = 0
            rw [(hc j).2, (hc i).2, sub_self]
        have hi : Integrable (H a w) (joint r i) := by
          apply hsections
          · intro q
            exact ((hψ.comp (huvS q)).mul (hDmeas.comp (hxS q))).const_mul _
          · intro q
            exact ((hψI q).mul_bdd (hDmeas.comp (hxS q)).aestronglyMeasurable
              (Filter.Eventually.of_forall (fun ω => by
                rw [Real.norm_eq_abs]
                exact hDB (a.val + w) (B r q ω)))).const_mul _
        refine ⟨hi, hsections_zero r i _ hi (fun q => ?_)⟩
        let J := c a / ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial w : ℝ))
        change (∫ ω, J * (((ψ ∘ UV r q) * (D (a.val + w) ∘ B r q)) ω) ∂μ) = 0
        rw [integral_const_mul,
          (((hcoup r).2.2 q).symm.comp hψ hDmeas).integral_mul
            (hψ.comp (huvS q)).aestronglyMeasurable (hDmeas.comp (hxS q)).aestronglyMeasurable,
          hψ0 q, zero_mul, mul_zero]
      let S (z : Ω × P r i) := ∑ o ∈ Finset.Icc 1 b,
        ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ w ∈ yurinskiiMultiIndices d o, H a w z
      have hiH (o : ℕ) (ho : o ∈ Finset.Icc 1 b) (a : ↥(yurinskiiMultiIndices d ell))
          (w : Fin d → ℕ) (hw : w ∈ yurinskiiMultiIndices d o) :
          Integrable (H a w) (joint r i) ∧ (∫ z, H a w z ∂joint r i) = 0 := by
        have ho' := Finset.mem_Icc.mp ho
        exact hH a w (by rw [hdeg hw]; exact ho'.1) (by rw [hdeg hw]; exact ho'.2.trans hbm)
      have hSi (o : ℕ) (ho : o ∈ Finset.Icc 1 b) : Integrable
          (fun z => ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ w ∈ yurinskiiMultiIndices d o, H a w z)
          (joint r i) := integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun w hw => (hiH o ho a w hw).1))
      have hSI : Integrable S (joint r i) := integrable_finset_sum _ hSi
      have hS0 : (∫ z, S z ∂joint r i) = 0 := by
        unfold S
        rw [integral_finset_sum _ hSi]
        apply Finset.sum_eq_zero
        intro o ho
        rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun w hw => (hiH o ho a w hw).1))]
        apply Finset.sum_eq_zero
        intro a _
        rw [integral_finset_sum _ (fun w hw => (hiH o ho a w hw).1)]
        exact Finset.sum_eq_zero (fun w hw => (hiH o ho a w hw).2)
      have hS (z : Ω × P r i) : S z = (∑ o ∈ Finset.Icc 1 b, L o (x z) (v z)) -
          (∑ o ∈ Finset.Icc 1 b, L o (x z) (u z)) := by
        unfold S L
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro o _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        unfold H
        ring
      rw [hT, ← integral_const_mul, ← sub_zero (∫ z, (F (x z + v z) - F (x z + u z)) ∂joint r i), ← hS0]
      rw [← integral_sub hTI hSI]
      apply integral_mono (hTI.sub hSI) ((hGI r).const_mul _)
      intro z
      change F (x z + v z) - F (x z + u z) - S z ≤ K i ell * G r z
      have ev := hExp (x z) (v z)
      have eu := hExp (x z) (u z)
      have e : F (x z + v z) - F (x z + u z) - S z = R (x z) (v z) - R (x z) (u z) := by
        rw [hS]
        linarith only [ev, eu]
      rw [e]
      have h1 := (abs_le.mp (hR (x z) (v z))).2
      have h2 := (abs_le.mp (hR (x z) (u z))).1
      change _ ≤ K i ell * (φ b (u z) + φ b (v z))
      rw [mul_add]
      linarith only [h1, h2]
    calc
      _ ≤ (1 / (n : ℝ)) * ∑ r : Fin n, K i ell * (∫ z, G r z ∂joint r i) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hslot r)) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (n : ℝ)), mul_assoc, hGavg]
  change (1 / (n : ℝ) ^ 2) * (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    ∑ ell ∈ Finset.Icc 1 k, T r i j ell) ≤ _
  have hrearr (S : Finset ℕ) :
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ S, T r i j ell) =
      ∑ ell ∈ S, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, T r i j ell := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := S)]
  have hfilter : (Finset.Icc 1 k).filter (fun ell => m < ell) = Finset.Icc (m+1) k := by
    ext ell
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hhigh :
      (∑ ell ∈ Finset.Icc 1 k, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, T r i j ell) =
      ∑ ell ∈ Finset.Icc (m+1) k, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, T r i j ell := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ell he
    by_cases h : m < ell
    · rw [if_pos h]
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun r _ => hlow r ell (Finset.mem_Icc.mp he).1 (by omega))
  have hturn (ell : ℕ) :
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, T r i j ell) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, T r i j ell := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [hrearr, hhigh]
  simp_rw [hturn]
  rw [Finset.sum_comm]
  have hscale : (1 / (n : ℝ) ^ 2) = (1 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
  rw [hscale, mul_assoc]
  simp_rw [Finset.mul_sum]
  unfold yurinskiiGamma
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro ell he
  calc
    _ ≤ ∑ j : Fin n, (1 / (n : ℝ)) * (K i ell * ((β ell i + β ell j) / 2)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpair i j ell he) (show 0 ≤ 1 / (n : ℝ) by positivity)
    _ = _ := by
      have halg (a z : ℝ) : (1 / (n : ℝ)) * (K i ell * ((a + z) / 2)) =
          (K i ell / 2 / (n : ℝ)) * a + (K i ell / 2 / (n : ℝ)) * z := by ring
      simp_rw [halg, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = _ * ((∑ j : Fin n, β ell j) / (n : ℝ) + β ell i) * _
      unfold K
      field_simp [hnR, ne_of_gt (Real.rpow_pos_of_pos heta gamma)]
      <;> ring
  /- @proof-region region.target-node.session.7ac20fb261ab57e6 end -/

end Statlib.Imported

