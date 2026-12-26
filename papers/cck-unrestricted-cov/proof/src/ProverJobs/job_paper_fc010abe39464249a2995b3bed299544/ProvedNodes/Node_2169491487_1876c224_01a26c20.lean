import Statlib.StatFoundation.BasicAnalysis.CompactSelfAdjoint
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
theorem ambient_conditional_coefficient_norm_1876c224 : ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : MeasurableSpace Ω) (hH : H ≤ mOmega) {n r : ℕ}
    (Z : Fin n → Ω → Support r) (x y rho : Fin n → Ω → ℝ)
    (delta B : ℝ) (hdelta : 0 ≤ delta) (hB : 0 ≤ B)
    (hZ : ∀ i : Fin n, @Measurable Ω (Support r) mOmega inferInstance (Z i) ∧
      @MemLp (Support r) inferInstance Ω mOmega inferInstance (Z i) 2 P)
    (hx : ∀ i : Fin n, @Measurable Ω ℝ mOmega inferInstance (x i))
    (hy : ∀ i : Fin n, @Measurable Ω ℝ mOmega inferInstance (y i))
    (hrho : ∀ i : Fin n, @Measurable Ω ℝ mOmega inferInstance (rho i))
    (hbounds : ∀ᵐ omega ∂P, ∀ i : Fin n,
      |x i omega| ≤ delta ∧ |y i omega| ≤ delta ∧ |rho i omega| ≤ B)
    (hSecond : ∀ᵐ omega ∂P,
      ((1 : Matrix (Fin r) (Fin r) ℝ) -
        @condSecond Ω mOmega n r P H Z (fun _ _ => (1 : ℝ)) omega).PosSemidef)
    (s : ℕ) (hs : s = 1 ∨ s = 2),
    let S := @condSecond Ω mOmega n r P H Z
    let K : Ω → Matrix (Fin r) (Fin r) ℝ :=
      S (fun i omega => (if s = 1 then x i omega else x i omega * y i omega) * rho i omega)
    (∀ omega : Ω, (K omega).IsSymm) ∧
      (∀ᵐ omega ∂P, opNorm (K omega) ≤ delta ^ s * B) ∧
      (s = 2 → ∀ M2 : ℝ, 0 ≤ M2 →
        (∀ᵐ omega ∂P,
          (M2 • (1 : Matrix (Fin r) (Fin r) ℝ) -
            S (fun i sample => x i sample ^ (2 : ℕ)) omega).PosSemidef ∧
          (M2 • (1 : Matrix (Fin r) (Fin r) ℝ) -
            S (fun i sample => y i sample ^ (2 : ℕ)) omega).PosSemidef) →
        (∀ᵐ omega ∂P, opNorm (K omega) ≤ M2 * B)) ∧
      (s = 1 → (∀ᵐ omega ∂P, ∀ i : Fin n, rho i omega = 1) → K =ᵐ[P] S x) ∧
      ((∀ᵐ omega ∂P, ∀ i : Fin n, rho i omega = 0) →
        K =ᵐ[P] (fun _ : Ω => (0 : Matrix (Fin r) (Fin r) ℝ))) := by
  /- @proof-region region.target-node.session.43eda9e080472e1f begin -/
  classical
  intro Ω mOmega P hP H hH n r Z x y rho delta B hdelta hB hZ hx hy hrho hbounds hSecond s hs
  letI : MeasurableSpace Ω := mOmega
  let S := @condSecond Ω mOmega n r P H Z
  let a : Fin n → Ω → ℝ := fun i t => (if s = 1 then x i t else x i t * y i t) * rho i t
  change (∀ t, (S a t).IsSymm) ∧ _
  let u : Fin n → Fin r → Ω → ℝ := fun i k t => EuclideanSpace.equiv (Fin r) ℝ (Z i t) k
  have hu (i : Fin n) (k : Fin r) : Measurable (u i k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) k).measurable.comp (hZ i).1
  have huLp (i : Fin n) (k : Fin r) : MemLp (u i k) 2 P :=
    (hZ i).2.mono (hu i k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => PiLp.norm_apply_le (Z i t) k)
  have hint (c : Fin n → Ω → ℝ) (hc : ∀ i, Measurable (c i)) (C : ℝ)
      (hb : ∀ᵐ t ∂P, ∀ i, |c i t| ≤ C) (i : Fin n) (k l : Fin r) :
      Integrable (fun t => u i k t * u i l t * c i t) P := by
    have hg : Integrable (fun t => u i k t * u i l t) P :=
      (huLp i k).integrable_mul (huLp i l)
    have hb' : ∀ᵐ t ∂P, ‖c i t‖ ≤ C := by
      filter_upwards [hb] with t ht using ht i
    simpa only [mul_comm (c i _)] using hg.bdd_mul (hc i).aestronglyMeasurable hb'
  have hsym (c : Fin n → Ω → ℝ) (t : Ω) : (S c t).IsSymm := by
    change (S c t).transpose = S c t
    ext k l
    change (∑ i, condExp H P (fun v => u i l v * u i k v * c i v) t) =
      ∑ i, condExp H P (fun v => u i k v * u i l v * c i v) t
    simp only [mul_comm (u _ l _) (u _ k _)]
  have ha (i : Fin n) : Measurable (a i) := by
    by_cases h : s = 1
    · simpa only [a, if_pos h] using (hx i).mul (hrho i)
    · simpa only [a, if_neg h] using ((hx i).mul (hy i)).mul (hrho i)
  have hab : ∀ᵐ t ∂P, ∀ i, |a i t| ≤ delta ^ s * B := by
    filter_upwards [hbounds] with t ht
    intro i
    rcases ht i with ⟨hi, hj, hk⟩
    rcases hs with h | h
    · simp only [a, h, if_pos, pow_one, abs_mul]
      exact mul_le_mul hi hk (abs_nonneg _) hdelta
    · simp only [a, h, show ¬ (2 : ℕ) = 1 by decide, if_false, abs_mul, pow_two]
      exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) hdelta) hk (abs_nonneg _) (mul_nonneg hdelta hdelta)
  have hcongr (c d : Fin n → Ω → ℝ) (h : ∀ᵐ t ∂P, ∀ i, c i t = d i t) :
      S c =ᵐ[P] S d := by
    have he (k l : Fin r) (i : Fin n) :
        condExp H P (fun t => u i k t * u i l t * c i t) =ᵐ[P]
          condExp H P (fun t => u i k t * u i l t * d i t) := by
      apply condExp_congr_ae
      filter_upwards [h] with t ht using congrArg (fun z => u i k t * u i l t * z) (ht i)
    have hall : ∀ᵐ t ∂P, ∀ k l i, _ :=
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun l => ae_all_iff.mpr (he k l)))
    filter_upwards [hall] with t ht
    ext k l
    exact Finset.sum_congr rfl (fun i _ => ht k l i)
  let Q (M : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) : ℝ := z ⬝ᵥ M.mulVec z
  let F (c : Fin n → Ω → ℝ) (z : Fin r → ℝ) (i : Fin n) (t : Ω) : ℝ :=
    (∑ k, z k * u i k t) ^ 2 * c i t
  have hExpand (c : Fin n → Ω → ℝ) (z : Fin r → ℝ) (i : Fin n) (t : Ω) :
      F c z i t = ∑ k, ∑ l, (z k * z l) * (u i k t * u i l t * c i t) := by
    simp only [F, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hFint (c : Fin n → Ω → ℝ)
      (hc : ∀ i k l, Integrable (fun t => u i k t * u i l t * c i t) P)
      (z : Fin r → ℝ) (i : Fin n) : Integrable (F c z i) P := by
    simp only [show F c z i = fun t => ∑ k, ∑ l, (z k * z l) *
        (u i k t * u i l t * c i t) from funext (hExpand c z i)]
    exact integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
      (hc i k l).const_mul _
  have hRep (c : Fin n → Ω → ℝ)
      (hc : ∀ i k l, Integrable (fun t => u i k t * u i l t * c i t) P)
      (z : Fin r → ℝ) : ∀ᵐ t ∂P, Q (S c t) z = ∑ i, condExp H P (F c z i) t := by
    let f (i : Fin n) (k l : Fin r) (t : Ω) := (z k * z l) * (u i k t * u i l t * c i t)
    have hf (i : Fin n) (k l : Fin r) : Integrable (f i k l) P := (hc i k l).const_mul _
    have hsum {ι : Type} [Fintype ι] (g : ι → Ω → ℝ) (hg : ∀ j, Integrable (g j) P) :
        ∀ᵐ t ∂P, condExp H P (fun v => ∑ j, g j v) t = ∑ j, condExp H P (g j) t := by
      rw [show (fun v => ∑ j, g j v) = ∑ j, g j from funext (fun v => (Finset.sum_apply v _ _).symm)]
      filter_upwards [condExp_finset_sum (s := Finset.univ) (f := g) (fun j _ => hg j) H] with t ht
      simpa only [Finset.sum_apply] using ht
    have hlin (i : Fin n) : ∀ᵐ t ∂P, condExp H P (F c z i) t =
        ∑ k, ∑ l, (z k * z l) * condExp H P (fun v => u i k v * u i l v * c i v) t := by
      have E₁ : ∀ᵐ t ∂P, ∀ k, condExp H P (fun v => ∑ l, f i k l v) t =
          ∑ l, condExp H P (f i k l) t :=
        ae_all_iff.mpr fun k => hsum (f i k) (hf i k)
      have E₂ : ∀ᵐ t ∂P, ∀ k l, condExp H P (f i k l) t =
          (z k * z l) * condExp H P (fun v => u i k v * u i l v * c i v) t := by
        refine ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun l => ?_))
        exact condExp_smul (z k * z l) (fun v => u i k v * u i l v * c i v) H
      have E₃ := hsum (fun k v => ∑ l, f i k l v)
        (fun k => integrable_finset_sum _ fun l _ => hf i k l)
      rw [show F c z i = (fun v => ∑ k, ∑ l, f i k l v) from funext (hExpand c z i)]
      filter_upwards [E₁, E₂, E₃] with t h₁ h₂ h₃
      simp only [h₃, h₁, h₂]
    filter_upwards [ae_all_iff.mpr hlin] with t ht
    simp only [ht]
    unfold Q dotProduct Matrix.mulVec
    calc
      _ = ∑ k, ∑ l, ∑ i, (z k * z l) *
          condExp H P (fun v => u i k v * u i l v * c i v) t := by
        apply Finset.sum_congr rfl
        intro k _
        change z k * (∑ l, S c t k l * z l) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        change z k * ((∑ i, condExp H P (fun v => u i k v * u i l v * c i v) t) * z l) = _
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        let g (k l : Fin r) (i : Fin n) := (z k * z l) *
          condExp H P (fun v => u i k v * u i l v * c i v) t
        change (∑ k, ∑ l, ∑ i, g k l i) = ∑ i, ∑ k, ∑ l, g k l i
        calc
          _ = ∑ k, ∑ i, ∑ l, g k l i := by
            exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
  have hCont (M : Matrix (Fin r) (Fin r) ℝ) : Continuous (Q M) := by
    change Continuous (fun z : Fin r → ℝ => ∑ k, z k * (∑ l, M k l * z l))
    fun_prop
  have hEnvelope (c d : Fin n → Ω → ℝ) (C D : ℝ)
      (hc : ∀ i k l, Integrable (fun t => u i k t * u i l t * c i t) P)
      (hd : ∀ i k l, Integrable (fun t => u i k t * u i l t * d i t) P)
      (he : ∀ᵐ t ∂P, ∀ i, |a i t| ≤ C * c i t + D * d i t) :
      ∀ᵐ t ∂P, ∀ z, |Q (S a t) z| ≤ C * Q (S c t) z + D * Q (S d t) z := by
    have hai := hint a ha _ hab
    have hz (z : Fin r → ℝ) : ∀ᵐ t ∂P,
        |Q (S a t) z| ≤ C * Q (S c t) z + D * Q (S d t) z := by
      have hi (i : Fin n) : ∀ᵐ t ∂P,
          |condExp H P (F a z i) t| ≤ C * condExp H P (F c z i) t + D * condExp H P (F d z i) t := by
        let g : Ω → ℝ := fun t => C * F c z i t + D * F d z i t
        have hci := (hFint c hc z i).const_mul C
        have hdi := (hFint d hd z i).const_mul D
        have hg : Integrable g P := hci.add hdi
        have hG : ∀ᵐ t ∂P, condExp H P g t =
            C * condExp H P (F c z i) t + D * condExp H P (F d z i) t := by
          filter_upwards [condExp_add hci hdi H, condExp_smul C (F c z i) H,
            condExp_smul D (F d z i) H] with t h₁ h₂ h₃
          change condExp H P g t = _ at h₁
          rw [h₁]
          change condExp H P (C • F c z i) t + condExp H P (D • F d z i) t = _
          rw [show condExp H P (C • F c z i) t = C * condExp H P (F c z i) t from h₂,
            show condExp H P (D • F d z i) t = D * condExp H P (F d z i) t from h₃]
        have hpoint : ∀ᵐ t ∂P, |F a z i t| ≤ g t := by
          filter_upwards [he] with t ht
          let q := (∑ k, z k * u i k t) ^ 2
          have hq : 0 ≤ q := sq_nonneg _
          change |q * a i t| ≤ C * (q * c i t) + D * (q * d i t)
          rw [abs_mul, abs_of_nonneg hq]
          calc
            _ ≤ q * (C * c i t + D * d i t) := mul_le_mul_of_nonneg_left (ht i) hq
            _ = _ := by ring
        have hUpper : F a z i ≤ᶠ[ae P] g := by
          filter_upwards [hpoint] with t ht using (le_abs_self _).trans ht
        have hLower : (-F a z i) ≤ᶠ[ae P] g := by
          filter_upwards [hpoint] with t ht using (neg_le_abs _).trans ht
        have hN : ∀ᵐ t ∂P, condExp H P (-F a z i) t = -condExp H P (F a z i) t := by
          have h := condExp_smul (-1 : ℝ) (F a z i) H (μ := P)
          simpa only [neg_smul, one_smul] using h
        filter_upwards [hG, hN, condExp_mono (hFint a hai z i) hg hUpper,
          condExp_mono (hFint a hai z i).neg hg hLower] with t hG' hN' hp hm
        change condExp H P (F a z i) t ≤ condExp H P g t at hp
        change condExp H P (-F a z i) t ≤ condExp H P g t at hm
        rw [hN', hG'] at hm
        rw [hG'] at hp
        exact abs_le.mpr ⟨by linarith, hp⟩
      filter_upwards [hRep a hai z, hRep c hc z, hRep d hd z, ae_all_iff.mpr hi] with t ha' hc' hd' ht
      rw [ha', hc', hd', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ht i)
    have hRat : ∀ᵐ t ∂P, ∀ q : Fin r → ℚ,
        |Q (S a t) (fun k => (q k : ℝ))| ≤
          C * Q (S c t) (fun k => (q k : ℝ)) + D * Q (S d t) (fun k => (q k : ℝ)) :=
      ae_all_iff.mpr fun q => hz (fun k => (q k : ℝ))
    have hDense : DenseRange (fun q : Fin r → ℚ => fun k => (q k : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    filter_upwards [hRat] with t ht z
    refine hDense.induction_on z ?_ ht
    exact isClosed_le (hCont (S a t)).abs
      ((continuous_const.mul (hCont (S c t))).add (continuous_const.mul (hCont (S d t))))
  have hPSD (M : Matrix (Fin r) (Fin r) ℝ) (L : ℝ)
      (h : (L • (1 : Matrix (Fin r) (Fin r) ℝ) - M).PosSemidef) (z : Fin r → ℝ) :
      Q M z ≤ L * Q 1 z := by
    have hz := h.dotProduct_mulVec_nonneg z
    simp only [TrivialStar.star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul] at hz
    exact sub_nonneg.mp hz
  have hNorm (M : Matrix (Fin r) (Fin r) ℝ) (hm : M.IsSymm) (L : ℝ) (hL : 0 ≤ L)
      (hq : ∀ z, |Q M z| ≤ L * Q 1 z) : opNorm M ≤ L := by
    let e : Matrix (Fin r) (Fin r) ℝ ≃⋆ₐ[ℝ] (Support r →L[ℝ] Support r) :=
      Matrix.toEuclideanCLM
    let T := e M
    have hT : (T : Support r →ₗ[ℝ] Support r) = Matrix.toEuclideanLin M :=
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M
    have hM : star M = M := by
      ext k l
      change star (M l k) = M k l
      exact hm.apply k l
    have hSelf : IsSelfAdjoint T := by
      change star (e M) = e M
      rw [← StarHomClass.map_star e M, hM]
    have hQ (v : Support r) : inner ℝ (T v) v = Q M v.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, TrivialStar.star_trivial]
      change v.ofLp ⬝ᵥ ((T : Support r →ₗ[ℝ] Support r) v).ofLp = _
      rw [hT, Matrix.ofLp_toEuclideanLin_apply]
    have hI (v : Support r) : Q 1 v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        TrivialStar.star_trivial]
      change v.ofLp ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ).mulVec v.ofLp = _
      rw [Matrix.one_mulVec]
    have hnorm : opNorm M = ‖T‖ := by
      unfold opNorm
      congr 1
    rw [hnorm, Statlib.StatFoundation.BasicAnalysis.norm_eq_sSup_inner_self T hSelf]
    have hne : (Statlib.StatFoundation.BasicAnalysis.rayleighSet T).Nonempty := by
      refine ⟨0, (0 : Support r), by simp, by simp⟩
    refine csSup_le hne ?_
    intro b hb
    rcases hb with ⟨v, hv, rfl⟩
    rw [hQ]
    have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    calc
      _ ≤ L * Q 1 v.ofLp := hq _
      _ = L * ‖v‖ ^ 2 := by rw [hI]
      _ ≤ L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hL
  refine ⟨hsym a, ?_, ?_, ?_, ?_⟩
  · let c : Fin n → Ω → ℝ := fun _ _ => 1
    have hc := hint c (fun _ => measurable_const) 1
      (Filter.Eventually.of_forall fun t i => by simp [c])
    have he : ∀ᵐ t ∂P, ∀ i, |a i t| ≤ (delta ^ s * B) * c i t + 0 * c i t := by
      simpa [c] using hab
    filter_upwards [hEnvelope c c (delta ^ s * B) 0 hc hc he, hSecond] with t ht hst
    have hnon : 0 ≤ delta ^ s * B := mul_nonneg (pow_nonneg hdelta _) hB
    apply hNorm (S a t) (hsym a t) _ hnon
    intro z
    have hst' : ((1 : Matrix (Fin r) (Fin r) ℝ) - S c t).PosSemidef := hst
    have hq := hPSD (S c t) 1 (by simpa only [one_smul] using hst') z
    calc
      _ ≤ (delta ^ s * B) * Q (S c t) z := by simpa only [zero_mul, add_zero] using ht z
      _ ≤ (delta ^ s * B) * Q 1 z := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hq) hnon
  · intro hs₂ M2 hM2 hMom
    let c : Fin n → Ω → ℝ := fun i t => x i t ^ 2
    let d : Fin n → Ω → ℝ := fun i t => y i t ^ 2
    have hcB : ∀ᵐ t ∂P, ∀ i, |c i t| ≤ delta ^ 2 := by
      filter_upwards [hbounds] with t ht i
      have h := (ht i).1
      rw [show c i t = x i t ^ 2 from rfl, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    have hdB : ∀ᵐ t ∂P, ∀ i, |d i t| ≤ delta ^ 2 := by
      filter_upwards [hbounds] with t ht i
      have h := (ht i).2.1
      rw [show d i t = y i t ^ 2 from rfl, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    have hc := hint c (fun i => (hx i).pow_const _) _ hcB
    have hd := hint d (fun i => (hy i).pow_const _) _ hdB
    have he : ∀ᵐ t ∂P, ∀ i, |a i t| ≤ (B / 2) * c i t + (B / 2) * d i t := by
      filter_upwards [hbounds] with t ht i
      have hprod : |x i t| * |y i t| ≤ (c i t + d i t) / 2 := by
        have h := sq_nonneg (|x i t| - |y i t|)
        change |x i t| * |y i t| ≤ (x i t ^ 2 + y i t ^ 2) / 2
        nlinarith only [h, sq_abs (x i t), sq_abs (y i t)]
      simp only [a, hs₂, show ¬ (2 : ℕ) = 1 by decide, if_false, abs_mul]
      calc
        _ ≤ (|x i t| * |y i t|) * B :=
          mul_le_mul_of_nonneg_left (ht i).2.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ ((c i t + d i t) / 2) * B := mul_le_mul_of_nonneg_right hprod hB
        _ = _ := by ring
    filter_upwards [hEnvelope c d (B / 2) (B / 2) hc hd he, hMom] with t ht hmt
    apply hNorm (S a t) (hsym a t) _ (mul_nonneg hM2 hB)
    intro z
    have hcx := hPSD (S c t) M2 hmt.1 z
    have hdy := hPSD (S d t) M2 hmt.2 z
    have hhalf : 0 ≤ B / 2 := by positivity
    calc
      _ ≤ (B / 2) * Q (S c t) z + (B / 2) * Q (S d t) z := ht z
      _ ≤ (B / 2) * (M2 * Q 1 z) + (B / 2) * (M2 * Q 1 z) :=
        add_le_add (mul_le_mul_of_nonneg_left hcx hhalf) (mul_le_mul_of_nonneg_left hdy hhalf)
      _ = _ := by ring
  · intro h hr
    apply hcongr
    filter_upwards [hr] with t ht i
    simp [h, ht i]
  · intro hr
    have hz : S a =ᵐ[P] S (fun _ _ => 0) := by
      apply hcongr
      filter_upwards [hr] with t ht i
      simp [a, ht i]
    filter_upwards [hz] with t ht
    change S a t = 0
    rw [ht]
    ext k l
    change (∑ i : Fin n, condExp H P (fun v => u i k v * u i l v * 0) t) = 0
    simp only [mul_zero]
    have hz' : condExp H P (0 : Ω → ℝ) = 0 := condExp_zero
    change (∑ _i : Fin n, condExp H P (0 : Ω → ℝ) t) = 0
    simp [hz']
  /- @proof-region region.target-node.session.43eda9e080472e1f end -/

end

end Statlib.Imported

