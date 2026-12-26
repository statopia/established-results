import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem orthogonal_projection_norm_formula_6e006167 : ∀ (m k : ℕ) (hkm : k ≤ m) (μ : ℝ) (D : ℕ)
    (g : (Edge m → ℝ) → ℝ)
    (hg : IsOrthogonalPolynomialProjection m k μ D g),
    ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
      ∑ d ∈ Finset.range (D + 1),
        (μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.972cd24047d68c10 begin -/
  intro m k hkm μ D g hg
  classical
  let Idx := {α : Edge m → Fin (D + 1) // ∑ e : Edge m, (α e).val ≤ D}
  let He : Idx → (Edge m → ℝ) → ℝ := fun α y =>
    ∏ e : Edge m, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val (y e)
  let Lker : Equiv.Perm (Fin m) → (Edge m → ℝ) → ℝ := fun π y =>
    Real.exp (μ * (∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0) -
      μ ^ 2 * ((cliqueEdges m k π).ncard : ℝ) / 2)
  have hpoly : IsPolynomialDegreeLE m D g := hg.1
  have hExpand : ∃ c : Idx → ℝ, ∀ y : Edge m → ℝ, g y = ∑ α : Idx, c α * He α y := by
    let hR : ℕ → Polynomial ℝ := fun n =>
      (Polynomial.hermite n).map (Int.castRingHom ℝ)
    have hR_natDegree_le : ∀ n : ℕ, (hR n).natDegree ≤ n := by
      intro n
      have h := Polynomial.natDegree_map_le (f := Int.castRingHom ℝ)
        (p := Polynomial.hermite n)
      simpa [hR, Polynomial.natDegree_hermite] using h
    have hR_coeff_self : ∀ n : ℕ, (hR n).coeff n = 1 := by
      intro n
      simp [hR, Polynomial.coeff_hermite_self]
    have huniv_span : ∀ (n : ℕ) (P : Polynomial ℝ), P.natDegree ≤ n →
        ∃ a : ℕ → ℝ, (∀ r : ℕ, n < r → a r = 0) ∧
          P = ∑ r ∈ Finset.range (n + 1), Polynomial.C (a r) * hR r := by
      intro n
      induction n with
      | zero =>
        intro P hP
        have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP
        refine ⟨fun r => if r = 0 then P.coeff 0 else 0, ?_, ?_⟩
        · intro r hr
          have hrne : r ≠ 0 := by omega
          simp [hrne]
        · rw [Polynomial.as_sum_range P, hP0]
          simp [hR, Polynomial.hermite_zero]
      | succ n ih =>
        intro P hP
        by_cases hle : P.natDegree ≤ n
        · obtain ⟨a, ha0, ha⟩ := ih P hle
          let a' : ℕ → ℝ := fun r => if r = n + 1 then 0 else a r
          refine ⟨a', ?_, ?_⟩
          · intro r hr
            have hrne : r ≠ n + 1 := by omega
            have hrn : n < r := by omega
            simp [a', hrne, ha0 r hrn]
          · rw [Finset.sum_range_succ]
            have hsum_eq : (∑ r ∈ Finset.range (n + 1),
                Polynomial.C (a' r) * hR r) =
                ∑ r ∈ Finset.range (n + 1), Polynomial.C (a r) * hR r := by
              apply Finset.sum_congr rfl
              intro r hr
              have hrne : r ≠ n + 1 := by
                have := Finset.mem_range.mp hr
                omega
              simp [a', hrne]
            rw [hsum_eq]
            simp [a']
            exact ha
        · have hdeg : P.natDegree = n + 1 := by omega
          let c : ℝ := P.coeff (n + 1)
          let Q : Polynomial ℝ := P - Polynomial.C c * hR (n + 1)
          have hQdeg : Q.natDegree ≤ n := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            by_cases hNeq : N = n + 1
            · subst N
              simp [Q, c, hR_coeff_self]
            · have hNgt : n + 1 < N := by omega
              have hPzero : P.coeff N = 0 := by
                exact (Polynomial.natDegree_le_iff_coeff_eq_zero.mp
                  (le_of_eq hdeg)) N hNgt
              have hRzero : (hR (n + 1)).coeff N = 0 := by
                exact (Polynomial.natDegree_le_iff_coeff_eq_zero.mp
                  (hR_natDegree_le (n + 1))) N hNgt
              simp [Q, hPzero, hRzero]
          obtain ⟨b, hb0, hb⟩ := ih Q hQdeg
          let a' : ℕ → ℝ := fun r => if r = n + 1 then c else b r
          refine ⟨a', ?_, ?_⟩
          · intro r hr
            have hrne : r ≠ n + 1 := by omega
            have hrn : n < r := by omega
            simp [a', hrne, hb0 r hrn]
          · have hQeq : Q = ∑ r ∈ Finset.range (n + 1),
                Polynomial.C (b r) * hR r := hb
            rw [Finset.sum_range_succ]
            have hsum_eq : (∑ r ∈ Finset.range (n + 1),
                Polynomial.C (a' r) * hR r) =
                ∑ r ∈ Finset.range (n + 1),
                  Polynomial.C (b r) * hR r := by
              apply Finset.sum_congr rfl
              intro r hr
              have hrne : r ≠ n + 1 := by
                have := Finset.mem_range.mp hr
                omega
              simp [a', hrne]
            rw [hsum_eq]
            simp only [a', if_pos rfl]
            have hPdecomp : P = Q + Polynomial.C c * hR (n + 1) := by
              simp [Q]
            rw [hPdecomp, hQeq]
    have hcast : ∀ (n : ℕ) (x : ℝ),
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x =
          (Polynomial.aeval x) (hR n) := by
      intro n x
      change (Polynomial.aeval x) (Polynomial.hermite n) =
        (Polynomial.aeval x)
          ((Polynomial.hermite n).map (Int.castRingHom ℝ))
      simp [hR, Polynomial.aeval_def, Polynomial.eval₂_map]
    let coordHerm : Edge m → ℕ → MvPolynomial (Edge m) ℝ := fun e n =>
      Polynomial.aeval (MvPolynomial.X e) (hR n)
    let HermMV : Idx → MvPolynomial (Edge m) ℝ := fun α =>
      ∏ e : Edge m, coordHerm e (α.1 e).val
    let V : Submodule ℝ (MvPolynomial (Edge m) ℝ) :=
      Submodule.span ℝ (Set.range HermMV)
    have hmono_prod : ∀ s : Edge m →₀ ℕ,
        (MvPolynomial.monomial s) (1 : ℝ) =
          ∏ e : Edge m, (MvPolynomial.X e) ^ (s e) := by
      intro s
      rw [← MvPolynomial.prod_X_pow_eq_monomial]
      exact Finset.prod_subset (Finset.subset_univ s.support)
        (by
          intro x _ hx
          have hx0 : s x = 0 := by
            simpa [Finsupp.mem_support_iff] using hx
          simp [hx0])
    have hmonomial_mem : ∀ s : Edge m →₀ ℕ,
        (s.sum fun _ e => e) ≤ D → (MvPolynomial.monomial s) (1 : ℝ) ∈ V := by
      intro s hsD
      have hex : ∀ e : Edge m,
          ∃ a : ℕ → ℝ, (∀ r : ℕ, s e < r → a r = 0) ∧
            (Polynomial.X : Polynomial ℝ) ^ (s e) =
              ∑ r ∈ Finset.range (s e + 1), Polynomial.C (a r) * hR r := by
        intro e
        exact huniv_span (s e) ((Polynomial.X : Polynomial ℝ) ^ (s e))
          (by rw [Polynomial.natDegree_X_pow])
      choose a ha0 haeq using hex
      have hcoord : ∀ e : Edge m,
          (MvPolynomial.X e) ^ (s e) =
            ∑ r ∈ Finset.range (s e + 1),
              MvPolynomial.C (a e r) * coordHerm e r := by
        intro e
        have h := congrArg
          (fun q : Polynomial ℝ =>
            (Polynomial.aeval (R := ℝ) (A := MvPolynomial (Edge m) ℝ)
              (MvPolynomial.X (R := ℝ) e)) q)
          (haeq e)
        simpa [coordHerm, Polynomial.aeval_def] using h
      have hprod_exp : (∏ e : Edge m, (MvPolynomial.X e) ^ (s e)) =
          ∑ σ ∈ Fintype.piFinset (fun e : Edge m => Finset.range (s e + 1)),
            ∏ e : Edge m,
              (MvPolynomial.C (a e (σ e)) * coordHerm e (σ e)) := by
        simp_rw [hcoord]
        exact Finset.prod_univ_sum
          (fun e : Edge m => Finset.range (s e + 1))
          (fun e r => MvPolynomial.C (a e r) * coordHerm e r)
      rw [hmono_prod s, hprod_exp]
      apply Submodule.sum_mem
      intro σ hσ
      have hσmem := Fintype.mem_piFinset.mp hσ
      have hσle : ∀ e : Edge m, σ e ≤ s e := by
        intro e
        have := Finset.mem_range.mp (hσmem e)
        omega
      have hsD' : (∑ e ∈ s.support, s e) ≤ D := by
        simpa only [Finsupp.sum] using hsD
      have hs_univ_eq : (∑ e : Edge m, s e) = ∑ e ∈ s.support, s e := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s.support)
        intro x _ hx
        have hx0 : s x = 0 := by
          simpa [Finsupp.mem_support_iff] using hx
        simp [hx0]
      have hsumσ_le_univ : (∑ e : Edge m, σ e) ≤ ∑ e : Edge m, s e :=
        Finset.sum_le_sum (by intro e _; exact hσle e)
      have hsumσ_D : (∑ e : Edge m, σ e) ≤ D :=
        hsumσ_le_univ.trans (by rw [hs_univ_eq]; exact hsD')
      have hσe_D : ∀ e : Edge m, σ e ≤ D := by
        intro e
        have hle : σ e ≤ ∑ x : Edge m, σ x :=
          Finset.single_le_sum (f := σ) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ e)
        exact hle.trans hsumσ_D
      let α : Idx := ⟨fun e => ⟨σ e, Nat.lt_succ_of_le (hσe_D e)⟩, by
        change (∑ e : Edge m, σ e) ≤ D
        exact hsumσ_D⟩
      have hterm_eq : (∏ e : Edge m,
            (MvPolynomial.C (a e (σ e)) * coordHerm e (σ e))) =
          (∏ e : Edge m, a e (σ e)) • HermMV α := by
        simp [HermMV, α, coordHerm, MvPolynomial.smul_eq_C_mul,
          Finset.prod_mul_distrib]
      rw [hterm_eq]
      exact Submodule.smul_mem V _
        (Submodule.subset_span ⟨α, rfl⟩)
    obtain ⟨p, hpdeg, hgeq⟩ := hpoly
    have hp_mem : p ∈ V := by
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro s hs
      have hsdeg : (s.sum fun _ e => e) ≤ D :=
        (MvPolynomial.le_totalDegree hs).trans hpdeg
      have hmon := hmonomial_mem s hsdeg
      have hterm_smul : (MvPolynomial.monomial s) (MvPolynomial.coeff s p) =
          MvPolynomial.coeff s p • (MvPolynomial.monomial s) (1 : ℝ) := by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq,
          MvPolynomial.monomial_eq]
        simp [mul_assoc]
      rw [hterm_smul]
      exact Submodule.smul_mem V _ hmon
    obtain ⟨c, hcsum⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_mem
    have hHerm_eval : ∀ (α : Idx) (y : Edge m → ℝ),
        MvPolynomial.eval y (HermMV α) = He α y := by
      intro α y
      simp only [HermMV, coordHerm, He, map_prod]
      apply Finset.prod_congr rfl
      intro e _
      rw [hcast]
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
        map_mul]
    refine ⟨c, ?_⟩
    intro y
    rw [hgeq]
    rw [← hcsum]
    dsimp only
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      hHerm_eval α y]
  have huni : ∀ n : ℕ,
      ∫ x : ℝ, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x *
        Real.exp (μ * x - μ ^ 2 / 2)
          ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal = μ ^ n := by
    let Q0 := ProbabilityTheory.gaussianReal 0 (1 : NNReal)
    let L : ℝ → ℝ := fun x => Real.exp (μ * x + -(2⁻¹ * μ * μ))
    have hshift_base :=
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
        (1 : ℝ) (by norm_num) 0 μ
    have hmeasL : Measurable (fun y : ℝ => ENNReal.ofReal (L y)) := by
      simpa [L, sub_eq_add_neg] using hshift_base.1
    have hdens : ProbabilityTheory.gaussianReal μ (1 : NNReal) =
        Q0.withDensity (fun y : ℝ => ENNReal.ofReal (L y)) := by
      simpa [Q0, L, sub_eq_add_neg] using hshift_base.2.1
    have hshift_poly : ∀ (p : Polynomial ℝ),
        ∫ x : ℝ, (Polynomial.aeval x) p * L x ∂Q0 =
          ∫ z : ℝ, (Polynomial.aeval (μ + z)) p ∂Q0 := by
      intro p
      have hfinite : ∀ᵐ y : ℝ ∂Q0, ENNReal.ofReal (L y) < ⊤ := by
        filter_upwards with y
        exact ENNReal.ofReal_lt_top
      have hmap : Measure.map (fun z : ℝ => μ + z) Q0 =
          ProbabilityTheory.gaussianReal μ (1 : NNReal) := by
        have h := ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := (1 : NNReal)) μ
        simpa [Q0] using h
      have h1 : ∫ y : ℝ, (Polynomial.aeval y) p
            ∂(ProbabilityTheory.gaussianReal μ (1 : NNReal)) =
          ∫ y : ℝ, (Polynomial.aeval y) p * L y ∂Q0 := by
        rw [hdens]
        rw [integral_withDensity_eq_integral_toReal_smul hmeasL hfinite]
        apply integral_congr_ae
        filter_upwards with y
        have hLnonneg : 0 ≤ L y := le_of_lt (Real.exp_pos _)
        rw [ENNReal.toReal_ofReal hLnonneg]
        simp [smul_eq_mul, mul_comm]
      have h2 : ∫ y : ℝ, (Polynomial.aeval y) p
            ∂(ProbabilityTheory.gaussianReal μ (1 : NNReal)) =
          ∫ z : ℝ, (Polynomial.aeval (μ + z)) p ∂Q0 := by
        rw [← hmap]
        exact MeasureTheory.integral_map
          (measurable_const_add μ).aemeasurable
          (by
            have hcont : Continuous (fun y : ℝ => (Polynomial.aeval y) p) := by
              simp [Polynomial.aeval_def]
              fun_prop
            exact hcont.aestronglyMeasurable)
      exact h1.symm.trans h2
    have hQ0_std : Q0 = Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := rfl
    have hhermite_poly : ∀ (p : Polynomial ℤ) (x : ℝ),
        (Polynomial.aeval x) p =
          (Polynomial.aeval x) (p.map (Int.castRingHom ℝ)) := by
      intro p x
      simp [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hmem_affine : ∀ (p : Polynomial ℤ),
        MemLp (fun z : ℝ => (Polynomial.aeval (μ + z)) p) 2 Q0 := by
      intro p
      let q : Polynomial ℝ :=
        (p.map (Int.castRingHom ℝ)).comp (Polynomial.C μ + Polynomial.X)
      have hq : (fun z : ℝ => (Polynomial.aeval (μ + z)) p) =
          fun z : ℝ => (Polynomial.aeval z) q := by
        funext z
        rw [hhermite_poly p (μ + z)]
        simp [q, Polynomial.aeval_def]
      rw [hq, hQ0_std]
      exact Statlib.StatFoundation.RandomVariable.Gaussian.memLp_polynomial_standard
        q (2 : ENNReal) (by norm_num)
    have hderiv : ∀ (n : ℕ) (z : ℝ),
        HasDerivAt (fun z' : ℝ =>
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n (μ + z'))
          ((Polynomial.aeval (μ + z))
            (Polynomial.derivative (Polynomial.hermite n))) z := by
      intro n z
      have hlin : HasDerivAt (fun z' : ℝ => μ + z') (1 : ℝ) z := by
        simpa [add_comm] using (hasDerivAt_id z).const_add μ
      have hcomp :=
        (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval
          n (μ + z)).comp z hlin
      simpa [mul_comm] using hcomp
    let J : ℕ → ℝ := fun n =>
      ∫ z : ℝ,
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n (μ + z) ∂Q0
    have hJ : ∀ n : ℕ, J n = μ ^ n := by
      intro n
      induction n with
      | zero =>
        have h0 : J 0 = 1 := by
          simp [J, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
            Polynomial.hermite_zero]
        simpa [pow_zero] using h0
      | succ n ih =>
        let hfun : ℝ → ℝ := fun z =>
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n (μ + z)
        let hprime : ℝ → ℝ := fun z =>
          (Polynomial.aeval (μ + z)) (Polynomial.derivative (Polynomial.hermite n))
        have hm_h : MemLp hfun 2 Q0 :=
          hmem_affine (Polynomial.hermite n)
        have hm_hprime : MemLp hprime 2 Q0 :=
          hmem_affine (Polynomial.derivative (Polynomial.hermite n))
        have hm_z : MemLp (fun z : ℝ => z) 2 Q0 := by
          have hz := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
            (μ₀ := 0) (v := (1 : NNReal)) 1 (2 : ENNReal) (by norm_num)
          simpa [Q0, pow_one] using hz
        have hm_w : MemLp (fun z : ℝ => μ + z) 2 Q0 :=
          by simpa using hmem_affine (Polynomial.X : Polynomial ℤ)
        have hint_h : Integrable hfun Q0 := hm_h.integrable (by norm_num)
        have hint_hprime : Integrable hprime Q0 := hm_hprime.integrable (by norm_num)
        have hint_zh : Integrable (fun z : ℝ => z * hfun z) Q0 :=
          hm_z.integrable_mul hm_h
        have hint_wh : Integrable (fun z : ℝ => (μ + z) * hfun z) Q0 :=
          hm_w.integrable_mul hm_h
        have hint_μh : Integrable (fun z : ℝ => μ * hfun z) Q0 :=
          hint_h.const_mul μ
        have hpoint : ∀ z : ℝ,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (n + 1) (μ + z) =
              (μ + z) * hfun z - hprime z := by
          intro z
          simp [hfun, hprime, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
            Polynomial.hermite_succ]
        have hint_wh_sub : Integrable (fun z : ℝ => (μ + z) * hfun z - hprime z) Q0 :=
          hint_wh.sub hint_hprime
        have hstep1 : J (n + 1) =
            ∫ z : ℝ, ((μ + z) * hfun z - hprime z) ∂Q0 := by
          apply integral_congr_ae
          filter_upwards with z
          exact hpoint z
        have hstep2 : (∫ z : ℝ, ((μ + z) * hfun z - hprime z) ∂Q0) =
            (∫ z : ℝ, (μ + z) * hfun z ∂Q0) - ∫ z : ℝ, hprime z ∂Q0 :=
          integral_sub hint_wh hint_hprime
        have hsplit : (fun z : ℝ => (μ + z) * hfun z) =
            fun z : ℝ => μ * hfun z + z * hfun z := by
          funext z
          ring
        have hstep3 : (∫ z : ℝ, (μ + z) * hfun z ∂Q0) =
            ∫ z : ℝ, (μ * hfun z + z * hfun z) ∂Q0 := by
          rw [hsplit]
        have hstep4 : (∫ z : ℝ, (μ * hfun z + z * hfun z) ∂Q0) =
            (∫ z : ℝ, μ * hfun z ∂Q0) + ∫ z : ℝ, z * hfun z ∂Q0 :=
          integral_add hint_μh hint_zh
        have hstep5 : (∫ z : ℝ, μ * hfun z ∂Q0) = μ * J n := by
          rw [integral_const_mul]
        have hstein0 :=
          Statlib.StatFoundation.RandomVariable.Gaussian.standard_stein_identity
            hfun hprime (by simpa [hQ0_std] using hm_h)
            (by simpa [hQ0_std] using hm_hprime) (hderiv n)
        have hstein : (∫ z : ℝ, z * hfun z ∂Q0) = ∫ z : ℝ, hprime z ∂Q0 := by
          simpa [hQ0_std] using hstein0
        rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstein, ih]
        ring
    intro n
    let P : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
    have hleft_eq : (∫ x : ℝ,
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x *
          Real.exp (μ * x - μ ^ 2 / 2)
            ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) =
        ∫ x : ℝ, (Polynomial.aeval x) P * L x ∂Q0 := by
      rw [hQ0_std]
      apply integral_congr_ae
      filter_upwards with x
      have hL : Real.exp (μ * x - μ ^ 2 / 2) = L x := by
        simp only [L]
        congr 1
        ring
      rw [hL]
      change (Polynomial.aeval x) (Polynomial.hermite n) * L x =
        (Polynomial.aeval x) P * L x
      rw [hhermite_poly]
    have hright_eq : (∫ z : ℝ,
        (Polynomial.aeval (μ + z)) P ∂Q0) = J n := by
      apply integral_congr_ae
      filter_upwards with z
      change (Polynomial.aeval (μ + z)) P =
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n (μ + z)
      rw [← hhermite_poly (Polynomial.hermite n) (μ + z)]
    rw [hleft_eq, hshift_poly P, hright_eq, hJ n]
  have hcont_herm : ∀ n : ℕ,
      Continuous (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x) := by
    intro n
    have hdiff : Differentiable ℝ (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x) := fun x =>
      (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval
        n x).differentiableAt
    exact hdiff.continuous
  have hmulti_orth : ∀ α β : Idx,
      ∫ y : Edge m → ℝ, He α y * He β y ∂(nullMeasure m) =
        if α = β then ∏ e : Edge m, (((α.1 e).val.factorial : ℕ) : ℝ) else 0 := by
    intro α β
    let gcoord : Edge m → ℝ → ℝ := fun e x =>
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x *
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β.1 e).val x
    have hcont_g : ∀ e : Edge m, Continuous (gcoord e) := by
      intro e
      exact (hcont_herm _).mul (hcont_herm _)
    have hfun : (fun y : Edge m → ℝ => He α y * He β y) =
        fun y : Edge m → ℝ => ∏ e : Edge m, gcoord e (y e) := by
      funext y
      simp [He, gcoord, Finset.prod_mul_distrib]
    have h_ind : ProbabilityTheory.iIndepFun
        (fun e : Edge m => fun y : Edge m → ℝ => gcoord e (y e)) (nullMeasure m) := by
      rw [nullMeasure]
      exact ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Edge m => ProbabilityTheory.gaussianReal 0 (1 : NNReal))
        (X := fun e x => gcoord e x)
        (fun e => (hcont_g e).measurable.aemeasurable)
    have hmap_eval : ∀ e : Edge m,
        Measure.map (Function.eval e) (nullMeasure m) =
          ProbabilityTheory.gaussianReal 0 (1 : NNReal) := by
      intro e
      rw [nullMeasure, MeasureTheory.Measure.pi_map_eval]
      simp
    have hcoord_int : ∀ e : Edge m,
        ∫ y : Edge m → ℝ, gcoord e (y e) ∂(nullMeasure m) =
          ∫ x : ℝ, gcoord e x ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
      intro e
      have hae : AEMeasurable (Function.eval e) (nullMeasure m) :=
        (measurable_pi_apply e).aemeasurable
      have hstrong : AEStronglyMeasurable (gcoord e)
          (Measure.map (Function.eval e) (nullMeasure m)) :=
        (hcont_g e).aestronglyMeasurable
      calc
        ∫ y : Edge m → ℝ, gcoord e (y e) ∂(nullMeasure m)
            = ∫ y : Edge m → ℝ, gcoord e (Function.eval e y) ∂(nullMeasure m) := rfl
        _ = ∫ x : ℝ, gcoord e x
              ∂Measure.map (Function.eval e) (nullMeasure m) := by
              exact (MeasureTheory.integral_map hae hstrong).symm
        _ = ∫ x : ℝ, gcoord e x
              ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
              rw [hmap_eval e]
    have hsingle : ∀ e : Edge m,
        ∫ x : ℝ, gcoord e x ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) =
          if (α.1 e).val = (β.1 e).val then
            (((α.1 e).val.factorial : ℕ) : ℝ) else 0 := by
      intro e
      change ∫ x : ℝ,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β.1 e).val x
            ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
        if (α.1 e).val = (β.1 e).val then
          (((α.1 e).val.factorial : ℕ) : ℝ) else 0
      have hbase : ∫ x : ℝ,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β.1 e).val x
            ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
          if (α.1 e).val = (β.1 e).val then
            (((β.1 e).val.factorial : ℕ) : ℝ) else 0 :=
        Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_mul_eq
          (α.1 e).val (β.1 e).val
      by_cases heq : (α.1 e).val = (β.1 e).val
      · rw [heq] at hbase ⊢
        simpa [gcoord] using hbase
      · simpa [gcoord, heq] using hbase
    have hprod_ind := ProbabilityTheory.iIndepFun.integral_prod_eq_prod_integral
      (μ := nullMeasure m) (X := fun (e : Edge m) (y : Edge m → ℝ) => gcoord e (y e)) h_ind
      (fun e => ((hcont_g e).comp (continuous_apply e)).aestronglyMeasurable)
    have hprod_int : (∫ y : Edge m → ℝ, He α y * He β y ∂(nullMeasure m)) =
        ∏ e : Edge m,
          (if (α.1 e).val = (β.1 e).val then
            (((α.1 e).val.factorial : ℕ) : ℝ) else 0) := by
      rw [hfun]
      calc
        ∫ y : Edge m → ℝ, ∏ e : Edge m, gcoord e (y e) ∂(nullMeasure m)
            = ∏ e : Edge m, ∫ y : Edge m → ℝ, gcoord e (y e) ∂(nullMeasure m) := by
                simpa using hprod_ind
        _ = ∏ e : Edge m,
              (if (α.1 e).val = (β.1 e).val then
                (((α.1 e).val.factorial : ℕ) : ℝ) else 0) := by
              apply Finset.prod_congr rfl
              intro e _
              rw [hcoord_int e, hsingle e]
    rw [hprod_int]
    by_cases hab : α = β
    · subst β
      simp
    · have hne_fun : α.1 ≠ β.1 := by
        intro hfun
        exact hab (Subtype.ext hfun)
      obtain ⟨e, he⟩ := Function.ne_iff.mp hne_fun
      have heval : (α.1 e).val ≠ (β.1 e).val := by
        intro hv
        exact he (Fin.ext hv)
      have hfaczero : (if (α.1 e).val = (β.1 e).val then
            (((α.1 e).val.factorial : ℕ) : ℝ) else 0) = 0 := by
        simp [heval]
      rw [Finset.prod_eq_zero (Finset.mem_univ e) hfaczero]
      simp [hab]
  have huniv_sq_int : ∀ n : ℕ,
      Integrable (fun x : ℝ =>
        (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x) ^ 2)
        (ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
    intro n
    have hm := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul n 0
    have hm' : MemLp (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x) (2 : ENNReal)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) := by
      simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
        Polynomial.hermite_zero] using hm
    exact hm'.integrable_sq
  have hHe_memLp : ∀ α : Idx, MemLp (He α) (2 : ENNReal) (nullMeasure m) := by
    intro α
    let f : Edge m → ℝ → ℝ := fun e x =>
      (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x) ^ 2
    have hint_prod : Integrable (fun y : Edge m → ℝ => ∏ e : Edge m, f e (y e))
        (Measure.pi fun _ : Edge m => ProbabilityTheory.gaussianReal 0 (1 : NNReal)) :=
      MeasureTheory.Integrable.fintype_prod_dep (μ := fun _ : Edge m =>
        ProbabilityTheory.gaussianReal 0 (1 : NNReal)) (f := f)
        (fun e => huniv_sq_int (α.1 e).val)
    have hint_sq : Integrable (fun y : Edge m → ℝ => (He α y) ^ 2) (nullMeasure m) := by
      simpa [nullMeasure, f, He, Finset.prod_pow] using hint_prod
    have hcont_He : Continuous (He α) := by
      simp only [He]
      exact continuous_finset_prod _ (fun e _ =>
        (hcont_herm (α.1 e).val).comp (continuous_apply e))
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      hcont_He.aestronglyMeasurable).mpr hint_sq
  have hLker_prod : ∀ (π : Equiv.Perm (Fin m)) (y : Edge m → ℝ),
      Lker π y =
        ∏ e : Edge m,
          (if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
    intro π y
    let S : Set (Edge m) := cliqueEdges m k π
    have hsum_exp : (∑ e : Edge m,
        if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0) =
        μ * (∑ e : Edge m, if e ∈ S then y e else 0) -
          μ ^ 2 * (S.ncard : ℝ) / 2 := by
      have hsum_y : (∑ e : Edge m, if e ∈ S then μ * y e else 0) =
          μ * (∑ e : Edge m, if e ∈ S then y e else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ S <;> simp [he]
      have hcount_one : (∑ e : Edge m, if e ∈ S then (1 : ℝ) else 0) =
          (S.ncard : ℝ) := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilter : (Finset.univ.filter (fun e : Edge m => e ∈ S)) = S.toFinset := by
          ext e
          simp
        rw [hfilter, ← Set.ncard_eq_toFinset_card' S]
      have hsum_const : (∑ e : Edge m, if e ∈ S then μ ^ 2 / 2 else 0) =
          (μ ^ 2 / 2) * (S.ncard : ℝ) := by
        have htmp : (∑ e : Edge m, if e ∈ S then μ ^ 2 / 2 else 0) =
            (μ ^ 2 / 2) * (∑ e : Edge m, if e ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ S <;> simp [he]
        rw [htmp, hcount_one]
      calc
        (∑ e : Edge m, if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0)
            = ∑ e : Edge m,
                ((if e ∈ S then μ * y e else 0) -
                  (if e ∈ S then μ ^ 2 / 2 else 0)) := by
                apply Finset.sum_congr rfl
                intro e _
                by_cases he : e ∈ S <;> simp [he]
        _ = (∑ e : Edge m, if e ∈ S then μ * y e else 0) -
              ∑ e : Edge m, if e ∈ S then μ ^ 2 / 2 else 0 := by
              simpa using (Finset.sum_sub_distrib
                (s := (Finset.univ : Finset (Edge m)))
                (f := fun e : Edge m => if e ∈ S then μ * y e else 0)
                (g := fun e : Edge m => if e ∈ S then μ ^ 2 / 2 else 0))
        _ = μ * (∑ e : Edge m, if e ∈ S then y e else 0) -
              (μ ^ 2 / 2) * (S.ncard : ℝ) := by rw [hsum_y, hsum_const]
        _ = μ * (∑ e : Edge m, if e ∈ S then y e else 0) -
              μ ^ 2 * (S.ncard : ℝ) / 2 := by ring
    have hprod_exp : (∏ e : Edge m,
          (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1)) =
        Real.exp (∑ e : Edge m,
          if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0) := by
      calc
        (∏ e : Edge m,
            (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1))
            = ∏ e : Edge m,
                Real.exp (if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0) := by
                apply Finset.prod_congr rfl
                intro e _
                by_cases he : e ∈ S <;> simp [he]
        _ = Real.exp (∑ e : Edge m,
              if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0) :=
              (Real.exp_sum Finset.univ _).symm
    calc
      Lker π y = Real.exp (μ * (∑ e : Edge m, if e ∈ S then y e else 0) -
            μ ^ 2 * (S.ncard : ℝ) / 2) := rfl
      _ = Real.exp (∑ e : Edge m,
            if e ∈ S then (μ * y e - μ ^ 2 / 2) else 0) := by rw [hsum_exp]
      _ = ∏ e : Edge m,
            (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := hprod_exp.symm
  have hexpint : Integrable (fun x : ℝ => Real.exp (2 * μ * x - μ ^ 2))
      (ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
    have hdom : Integrable (fun x : ℝ => Real.exp (|2 * μ| * |x|))
        (ProbabilityTheory.gaussianReal 0 (1 : NNReal)) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal
        (0 : ℝ) (1 : NNReal) |2 * μ|
    have hcont : Continuous (fun x : ℝ => Real.exp (2 * μ * x - μ ^ 2)) := by
      continuity
    apply hdom.mono' hcont.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * μ * x ≤ |2 * μ| * |x| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : 0 ≤ μ ^ 2 := sq_nonneg μ
    linarith
  have hL_memLp : ∀ π : Equiv.Perm (Fin m),
      MemLp (Lker π) (2 : ENNReal) (nullMeasure m) := by
    intro π
    let S : Set (Edge m) := cliqueEdges m k π
    let gcoord : Edge m → ℝ → ℝ := fun e x =>
      if e ∈ S then Real.exp (2 * μ * x - μ ^ 2) else 1
    have hint_coord : ∀ e : Edge m,
        Integrable (gcoord e) (ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
      intro e
      by_cases he : e ∈ S
      · simpa [gcoord, he] using hexpint
      · simpa [gcoord, he] using integrable_const (1 : ℝ)
    have hint_prod : Integrable (fun y : Edge m → ℝ => ∏ e : Edge m, gcoord e (y e))
        (Measure.pi fun _ : Edge m => ProbabilityTheory.gaussianReal 0 (1 : NNReal)) :=
      MeasureTheory.Integrable.fintype_prod_dep
        (μ := fun _ : Edge m => ProbabilityTheory.gaussianReal 0 (1 : NNReal))
        (f := gcoord) hint_coord
    have hsquare : (fun y : Edge m → ℝ => (Lker π y) ^ 2) =
        fun y : Edge m → ℝ => ∏ e : Edge m, gcoord e (y e) := by
      funext y
      rw [hLker_prod π y]
      change (∏ e : Edge m,
          (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1)) ^ 2 =
        ∏ e : Edge m, gcoord e (y e)
      simp only [gcoord]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S
      · simp only [he, if_true, sq]
        rw [← Real.exp_add]
        congr 1
        ring
      · simp [he]
    have hint_sq : Integrable (fun y : Edge m → ℝ => (Lker π y) ^ 2) (nullMeasure m) := by
      simpa [nullMeasure, hsquare] using hint_prod
    have hcont_L : Continuous (Lker π) := by
      have hlin : Continuous (fun y : Edge m → ℝ =>
          ∑ e : Edge m, if e ∈ S then y e else (0 : ℝ)) := by
        apply continuous_finset_sum
        intro e _
        by_cases he : e ∈ S
        · simpa [he] using (continuous_apply e : Continuous (fun y : Edge m → ℝ => y e))
        · simpa [he] using (continuous_const : Continuous (fun _ : Edge m → ℝ => (0 : ℝ)))
      have hexp_arg : Continuous (fun y : Edge m → ℝ =>
          μ * (∑ e : Edge m, if e ∈ S then y e else (0 : ℝ)) -
            μ ^ 2 * (S.ncard : ℝ) / 2) := by
        exact (continuous_const.mul hlin).sub continuous_const
      change Continuous (fun y : Edge m → ℝ => Real.exp (
        μ * (∑ e : Edge m, if e ∈ S then y e else (0 : ℝ)) -
          μ ^ 2 * (S.ncard : ℝ) / 2))
      exact Real.continuous_exp.comp hexp_arg
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      hcont_L.aestronglyMeasurable).mpr hint_sq
  have hPair_L : ∀ (π : Equiv.Perm (Fin m)) (α : Idx),
      ∫ y : Edge m → ℝ, Lker π y * He α y ∂(nullMeasure m) =
        if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then
          μ ^ (∑ e : Edge m, (α.1 e).val) else 0 := by
    intro π α
    let S : Set (Edge m) := cliqueEdges m k π
    let fcoord : Edge m → ℝ → ℝ := fun e x =>
      (if e ∈ S then Real.exp (μ * x - μ ^ 2 / 2) else 1) *
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x
    have hfun : (fun y : Edge m → ℝ => Lker π y * He α y) =
        fun y : Edge m → ℝ => ∏ e : Edge m, fcoord e (y e) := by
      funext y
      rw [hLker_prod π y]
      change (∏ e : Edge m,
          (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1)) *
        (∏ e : Edge m,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val (y e)) =
        ∏ e : Edge m,
          ((if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2) else 1) *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val (y e))
      rw [Finset.prod_mul_distrib]
    have hinter : (∫ y : Edge m → ℝ, Lker π y * He α y ∂(nullMeasure m)) =
        ∏ e : Edge m,
          ∫ x : ℝ, fcoord e x ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) := by
      rw [hfun, nullMeasure]
      exact MeasureTheory.integral_fintype_prod_eq_prod fcoord
    have hout : ∀ n : ℕ,
        ∫ x : ℝ,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x
            ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) =
          if n = 0 then 1 else 0 := by
      intro n
      change ∫ x : ℝ,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x
            ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
          if n = 0 then 1 else 0
      by_cases hn : n = 0
      · subst n
        simp [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
          Polynomial.hermite_zero]
      · simp only [hn, if_false]
        exact Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_eq_zero
          n (Nat.pos_of_ne_zero hn)
    have hsingle : ∀ e : Edge m,
        ∫ x : ℝ, fcoord e x ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal)) =
          if e ∈ S then μ ^ (α.1 e).val
          else if (α.1 e).val = 0 then 1 else 0 := by
      intro e
      by_cases he : e ∈ S
      · have hinside : (∫ x : ℝ,
            Real.exp (μ * x - μ ^ 2 / 2) *
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x
                ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal))) = μ ^ (α.1 e).val := by
          change (∫ x : ℝ,
            Real.exp (μ * x - μ ^ 2 / 2) *
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x
                ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) =
            μ ^ (α.1 e).val
          apply Eq.trans _ (huni (α.1 e).val)
          apply integral_congr_ae
          filter_upwards with x
          ring
        simp [fcoord, S, he, hinside]
      · have houtside : (∫ x : ℝ,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α.1 e).val x
              ∂(ProbabilityTheory.gaussianReal 0 (1 : NNReal))) =
            if (α.1 e).val = 0 then 1 else 0 := hout (α.1 e).val
        simp [fcoord, S, he, houtside]
    have hprod_int : (∫ y : Edge m → ℝ, Lker π y * He α y ∂(nullMeasure m)) =
        ∏ e : Edge m,
          (if e ∈ S then μ ^ (α.1 e).val
            else if (α.1 e).val = 0 then 1 else 0) := by
      rw [hinter]
      exact Finset.prod_congr rfl (fun e _ => hsingle e)
    rw [hprod_int]
    by_cases hsupp : ∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ S
    · rw [if_pos hsupp]
      have hproduct' : (∏ e : Edge m,
          (if e ∈ S then μ ^ (α.1 e).val
            else if (α.1 e).val = 0 then 1 else 0)) =
          ∏ e : Edge m, if e ∈ S then μ ^ (α.1 e).val else 1 := by
        apply Finset.prod_congr rfl
        intro e _
        by_cases he : e ∈ S
        · simp [he]
        · have hz : (α.1 e).val = 0 := by
            by_contra hne
            exact he (hsupp e hne)
          simp [he, hz]
      rw [hproduct']
      have hprod_filter : (∏ e : Edge m,
            if e ∈ S then μ ^ (α.1 e).val else 1) =
          ∏ e ∈ S.toFinset, μ ^ (α.1 e).val := by
        simpa [Set.mem_toFinset] using
          (Finset.prod_ite_mem_eq S.toFinset (fun e : Edge m => μ ^ (α.1 e).val))
      rw [hprod_filter, Finset.prod_pow_eq_pow_sum]
      have hfilter_zero : ∀ e : Edge m, e ∉ S → (α.1 e).val = 0 := by
        intro e he
        by_contra hne
        exact he (hsupp e hne)
      have hsum_indicator : (∑ e : Edge m, (α.1 e).val) =
          ∑ e : Edge m, if e ∈ S.toFinset then (α.1 e).val else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ S.toFinset
        · simp [he]
        · have he' : e ∉ S := by simpa [Set.mem_toFinset] using he
          simp [he, hfilter_zero e he']
      rw [hsum_indicator]
      rw [Finset.sum_ite_mem_eq]
    · rw [if_neg hsupp]
      push_neg at hsupp
      obtain ⟨e, hne, he⟩ := hsupp
      have hfac : (if e ∈ S then μ ^ (α.1 e).val
            else if (α.1 e).val = 0 then 1 else 0) = 0 := by
        simp [he, hne]
      exact Finset.prod_eq_zero (Finset.mem_univ e) hfac
  have hgL2 : MemLp g (2 : ENNReal) (nullMeasure m) := hg.2.1
  have hLL2 : MemLp (likelihoodRatio m k μ) (2 : ENNReal) (nullMeasure m) := hg.2.2.1
  have hkernel := clique_likelihood_kernel_146f2b35 m k hkm μ
  dsimp only at hkernel
  obtain ⟨hcard, hcond, havg, hpair, hmean, hLL2', hsecond⟩ := hkernel
  have hdiffL2 : MemLp (fun y => likelihoodRatio m k μ y - g y) (2 : ENNReal) (nullMeasure m) := hg.2.2.2.1
  have hperm_nonempty : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl (Fin m)⟩
  have hcardPerm_pos_nat : 0 < Fintype.card (Equiv.Perm (Fin m)) :=
    Fintype.card_pos_iff.mpr hperm_nonempty
  have hcardPerm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
    Nat.cast_pos.mpr hcardPerm_pos_nat
  have hcardPerm_ne : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 := ne_of_gt hcardPerm_pos
  have horth : ∀ h : (Edge m → ℝ) → ℝ,
      IsPolynomialDegreeLE m D h →
      MemLp h (2 : ENNReal) (nullMeasure m) →
        ∫ y, (likelihoodRatio m k μ y - g y) * h y ∂(nullMeasure m) = 0 := hg.2.2.2.2
  have hproj : ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
      ∫ y : Edge m → ℝ, g y * likelihoodRatio m k μ y ∂(nullMeasure m) := by
    have hint_g2 : Integrable (fun y : Edge m → ℝ => (g y) ^ 2) (nullMeasure m) :=
      hgL2.integrable_sq
    have hint_Lg : Integrable
        (fun y : Edge m → ℝ => likelihoodRatio m k μ y * g y) (nullMeasure m) :=
      hLL2.integrable_mul hgL2
    have hz := horth g hpoly hgL2
    have hsub : ∫ y : Edge m → ℝ, (likelihoodRatio m k μ y - g y) * g y
          ∂(nullMeasure m) =
        ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * g y ∂(nullMeasure m) -
          ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) := by
      rw [← integral_sub hint_Lg hint_g2]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hsub] at hz
    have hcomm : ∫ y : Edge m → ℝ, g y * likelihoodRatio m k μ y ∂(nullMeasure m) =
        ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * g y ∂(nullMeasure m) := by
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hcomm]
    linarith
  have hHe_poly : ∀ α : Idx, IsPolynomialDegreeLE m D (He α) := by
    intro α
    have hcast : ∀ (n : ℕ) (x : ℝ),
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n x =
          (Polynomial.aeval x)
            ((Polynomial.hermite n).map (Int.castRingHom ℝ)) := by
      intro n x
      change (Polynomial.aeval x) (Polynomial.hermite n) =
        (Polynomial.aeval x)
          ((Polynomial.hermite n).map (Int.castRingHom ℝ))
      simp [Polynomial.aeval_def, Polynomial.eval₂_map]
    let P : Edge m → MvPolynomial (Edge m) ℝ := fun e =>
      Polynomial.aeval (MvPolynomial.X e)
        ((Polynomial.hermite (α.1 e).val).map (Int.castRingHom ℝ))
    have hPdeg : ∀ e : Edge m, (P e).totalDegree ≤ (α.1 e).val := by
      intro e
      let p : Polynomial ℝ :=
        (Polynomial.hermite (α.1 e).val).map (Int.castRingHom ℝ)
      have hnat : p.natDegree ≤ (α.1 e).val := by
        dsimp [p]
        exact Polynomial.natDegree_map_le.trans
          (le_of_eq (Polynomial.natDegree_hermite (n := (α.1 e).val)))
      change (Polynomial.aeval (MvPolynomial.X e) p).totalDegree ≤ (α.1 e).val
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have hsum : (∑ i ∈ Finset.range (p.natDegree + 1),
            (algebraMap ℝ (MvPolynomial (Edge m) ℝ)) (p.coeff i) *
              (MvPolynomial.X e) ^ i).totalDegree ≤ p.natDegree := by
        apply MvPolynomial.totalDegree_finsetSum_le
        intro i hi
        have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          ((algebraMap ℝ (MvPolynomial (Edge m) ℝ)) (p.coeff i) *
              (MvPolynomial.X e) ^ i).totalDegree
              ≤ ((algebraMap ℝ (MvPolynomial (Edge m) ℝ)) (p.coeff i)).totalDegree +
                  ((MvPolynomial.X e) ^ i).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
          _ ≤ i := by
                have hC : ((algebraMap ℝ (MvPolynomial (Edge m) ℝ)) (p.coeff i)).totalDegree = 0 := by
                  simpa using MvPolynomial.totalDegree_C (R := ℝ)
                    (σ := Edge m) (p.coeff i)
                rw [hC, MvPolynomial.totalDegree_X_pow]
                simp
          _ ≤ p.natDegree := hi_le
      exact hsum.trans hnat
    refine ⟨∏ e : Edge m, P e, ?_, ?_⟩
    · calc
        (∏ e : Edge m, P e).totalDegree
            ≤ ∑ e : Edge m, (P e).totalDegree :=
              MvPolynomial.totalDegree_finset_prod Finset.univ P
        _ ≤ ∑ e : Edge m, (α.1 e).val :=
              Finset.sum_le_sum (fun e _ => hPdeg e)
        _ ≤ D := α.2
    · funext y
      change He α y = MvPolynomial.eval y (∏ e : Edge m, P e)
      rw [MvPolynomial.eval_prod]
      simp only [He]
      apply Finset.prod_congr rfl
      intro e _
      rw [hcast]
      change (Polynomial.aeval (y e))
          ((Polynomial.hermite (α.1 e).val).map (Int.castRingHom ℝ)) =
        MvPolynomial.eval y
          (Polynomial.aeval (MvPolynomial.X e)
            ((Polynomial.hermite (α.1 e).val).map (Int.castRingHom ℝ)))
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  obtain ⟨c, hc⟩ := hExpand
  let w : Idx → ℝ := fun α => ∏ e : Edge m, (((α.1 e).val.factorial : ℕ) : ℝ)
  have h_int_g_He : ∀ α : Idx,
      ∫ y : Edge m → ℝ, g y * He α y ∂(nullMeasure m) = c α * w α := by
    intro α
    have hpoint : ∀ y : Edge m → ℝ,
        g y * He α y = ∑ β : Idx, c β * (He β y * He α y) := by
      intro y
      rw [hc y, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      ring
    have hintegrand : ∀ β : Idx,
        Integrable (fun y : Edge m → ℝ => c β * (He β y * He α y))
          (nullMeasure m) := by
      intro β
      exact ((hHe_memLp β).integrable_mul (hHe_memLp α)).const_mul (c β)
    calc
      ∫ y : Edge m → ℝ, g y * He α y ∂(nullMeasure m)
          = ∫ y : Edge m → ℝ, (∑ β : Idx, c β * (He β y * He α y))
              ∂(nullMeasure m) := by
              apply integral_congr_ae
              filter_upwards with y
              exact hpoint y
      _ = ∑ β : Idx,
            ∫ y : Edge m → ℝ, c β * (He β y * He α y) ∂(nullMeasure m) := by
            rw [integral_finset_sum]
            intro β _
            exact hintegrand β
      _ = ∑ β : Idx, c β *
            ∫ y : Edge m → ℝ, He β y * He α y ∂(nullMeasure m) := by
            apply Finset.sum_congr rfl
            intro β _
            rw [integral_const_mul]
      _ = ∑ β : Idx, c β * (if β = α then w β else 0) := by
            apply Finset.sum_congr rfl
            intro β _
            rw [hmulti_orth β α]
      _ = c α * w α := by
            rw [Finset.sum_eq_single α]
            · simp [w]
            · intro β _ hβ
              simp [hβ]
            · intro hnot
              simp at hnot
  have h_int_L_He : ∀ α : Idx,
      ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * He α y ∂(nullMeasure m) =
        ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) *
          ∑ π : Equiv.Perm (Fin m),
            if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then
              μ ^ (∑ e : Edge m, (α.1 e).val) else 0 := by
    intro α
    have havg_ae : likelihoodRatio m k μ =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), Lker π y := by
      simpa [Lker] using havg
    have hint_pair : ∀ π : Equiv.Perm (Fin m),
        Integrable (fun y : Edge m → ℝ => Lker π y * He α y) (nullMeasure m) := by
      intro π
      exact (hL_memLp π).integrable_mul (hHe_memLp α)
    have h_ae : (fun y : Edge m → ℝ => likelihoodRatio m k μ y * He α y) =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), (Lker π y * He α y) := by
      filter_upwards [havg_ae] with y hy
      rw [hy]
      rw [mul_assoc, Finset.sum_mul]
    have hsum_int : (∫ y : Edge m → ℝ,
          ∑ π : Equiv.Perm (Fin m), (Lker π y * He α y) ∂(nullMeasure m)) =
        ∑ π : Equiv.Perm (Fin m),
          ∫ y : Edge m → ℝ, Lker π y * He α y ∂(nullMeasure m) := by
      rw [integral_finset_sum]
      intro π _
      exact hint_pair π
    calc
      ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * He α y ∂(nullMeasure m)
          = ∫ y : Edge m → ℝ,
              ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin m), (Lker π y * He α y))
              ∂(nullMeasure m) := by
              apply integral_congr_ae
              filter_upwards [h_ae] with y hy
              exact hy
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∫ y : Edge m → ℝ,
              ∑ π : Equiv.Perm (Fin m), (Lker π y * He α y)
              ∂(nullMeasure m) := by
              rw [integral_const_mul]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              ∫ y : Edge m → ℝ, Lker π y * He α y ∂(nullMeasure m) := by
              rw [hsum_int]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then
                μ ^ (∑ e : Edge m, (α.1 e).val) else 0 := by
              congr 1
              apply Finset.sum_congr rfl
              intro π _
              rw [hPair_L π α]
  have h_coeff : ∀ α : Idx,
      c α * w α =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m),
            if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then
              μ ^ (∑ e : Edge m, (α.1 e).val) else 0 := by
    intro α
    have hz := horth (He α) (hHe_poly α) (hHe_memLp α)
    have hint_LHe : Integrable
        (fun y : Edge m → ℝ => likelihoodRatio m k μ y * He α y) (nullMeasure m) :=
      hLL2.integrable_mul (hHe_memLp α)
    have hint_gHe : Integrable
        (fun y : Edge m → ℝ => g y * He α y) (nullMeasure m) :=
      hgL2.integrable_mul (hHe_memLp α)
    have hsub : ∫ y : Edge m → ℝ,
          (likelihoodRatio m k μ y - g y) * He α y ∂(nullMeasure m) =
        ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * He α y ∂(nullMeasure m) -
          ∫ y : Edge m → ℝ, g y * He α y ∂(nullMeasure m) := by
      rw [← integral_sub hint_LHe hint_gHe]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hsub] at hz
    have heq_int : ∫ y : Edge m → ℝ, g y * He α y ∂(nullMeasure m) =
        ∫ y : Edge m → ℝ, likelihoodRatio m k μ y * He α y ∂(nullMeasure m) := by
      linarith
    rw [← h_int_g_He α, heq_int, h_int_L_He α]
  have hnorm_sum : ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
      ∑ α : Idx, c α * (c α * w α) := by
    have hint_term : ∀ α : Idx, Integrable
        (fun y : Edge m → ℝ =>
          c α * (likelihoodRatio m k μ y * He α y)) (nullMeasure m) := by
      intro α
      exact (hLL2.integrable_mul (hHe_memLp α)).const_mul (c α)
    calc
      ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m)
          = ∫ y : Edge m → ℝ, g y * likelihoodRatio m k μ y ∂(nullMeasure m) := hproj
      _ = ∫ y : Edge m → ℝ,
            ∑ α : Idx, c α * (likelihoodRatio m k μ y * He α y)
            ∂(nullMeasure m) := by
            apply integral_congr_ae
            filter_upwards with y
            rw [hc y, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro α _
            ring
      _ = ∑ α : Idx,
            ∫ y : Edge m → ℝ,
              c α * (likelihoodRatio m k μ y * He α y) ∂(nullMeasure m) := by
            rw [integral_finset_sum]
            intro α _
            exact hint_term α
      _ = ∑ α : Idx,
            c α * ∫ y : Edge m → ℝ,
              likelihoodRatio m k μ y * He α y ∂(nullMeasure m) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [integral_const_mul]
      _ = ∑ α : Idx, c α * (c α * w α) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [h_int_L_He α, ← h_coeff α]
  let dα : Idx → ℕ := fun α => ∑ e : Edge m, (α.1 e).val
  let ind : Idx → Equiv.Perm (Fin m) → ℝ := fun α π =>
    if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then 1 else 0
  let N : Idx → ℝ := fun α => ∑ π : Equiv.Perm (Fin m), ind α π
  have hw_pos : ∀ α : Idx, 0 < w α := by
    intro α
    simp only [w]
    apply Finset.prod_pos
    intro e _
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnorm_alpha : ∀ α : Idx,
      c α * (c α * w α) =
        ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
          μ ^ (2 * dα α) * (N α) ^ 2 / w α := by
    intro α
    have hwne : w α ≠ 0 := ne_of_gt (hw_pos α)
    have hsum_factor : (∑ π : Equiv.Perm (Fin m),
          if (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π) then
            μ ^ (dα α) else (0 : ℝ)) =
        μ ^ (dα α) * N α := by
      dsimp [N, ind]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      by_cases hπ : (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π)
      · simp [hπ]
      · simp [hπ]
    have hA : c α * w α =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * μ ^ (dα α) * N α := by
      rw [h_coeff α]
      dsimp [dα] at hsum_factor
      rw [hsum_factor]
      ring
    calc
      c α * (c α * w α) = (c α * w α) ^ 2 / w α := by
        field_simp [hwne]
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            μ ^ (dα α) * N α) ^ 2 / w α := by rw [hA]
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            μ ^ (2 * dα α) * (N α) ^ 2 / w α := by
        have hpow : (μ ^ (dα α)) ^ 2 = μ ^ (2 * dα α) := by
          rw [sq, ← pow_add]
          congr 1
          omega
        simp only [mul_pow, inv_pow, hpow]
  have hnorm_avg : ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
      ∑ α : Idx,
        (((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
          μ ^ (2 * dα α) * (N α) ^ 2 / w α) := by
    rw [hnorm_sum]
    apply Finset.sum_congr rfl
    intro α _
    exact hnorm_alpha α
  have hN_sq : ∀ α : Idx,
      (N α) ^ 2 =
        ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          if (∀ e : Edge m, (α.1 e).val ≠ 0 →
              e ∈ cliqueEdges m k π ∩ cliqueEdges m k π') then (1 : ℝ) else 0 := by
    intro α
    dsimp [N, ind]
    rw [sq]
    change (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), ind α π) *
        (∑ π' ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), ind α π') =
      ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        if (∀ e : Edge m, (α.1 e).val ≠ 0 →
            e ∈ cliqueEdges m k π ∩ cliqueEdges m k π') then (1 : ℝ) else 0
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro π' _
    by_cases h1 : (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π)
    · by_cases h2 : (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ cliqueEdges m k π')
      · have h12 : (∀ e : Edge m, (α.1 e).val ≠ 0 →
            e ∈ cliqueEdges m k π ∩ cliqueEdges m k π') := by
          intro e he
          exact ⟨h1 e he, h2 e he⟩
        simp only [ind]
        rw [if_pos h1, if_pos h2, if_pos h12]
        norm_num
      · have h12 : ¬ (∀ e : Edge m, (α.1 e).val ≠ 0 →
            e ∈ cliqueEdges m k π ∩ cliqueEdges m k π') := by
          intro hc
          apply h2
          intro e he
          exact (hc e he).2
        simp only [ind]
        rw [if_pos h1, if_neg h2, if_neg h12]
        norm_num
    · have h12 : ¬ (∀ e : Edge m, (α.1 e).val ≠ 0 →
          e ∈ cliqueEdges m k π ∩ cliqueEdges m k π') := by
        intro hc
        apply h1
        intro e he
        exact (hc e he).1
      simp only [ind]
      rw [if_neg h1, if_neg h12]
      simp
  have hMulti : ∀ (I : Finset (Edge m)) (d : ℕ), d ≤ D →
      (∑ α : Idx,
        if dα α = d ∧ (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I)
        then (1 : ℝ) / w α else 0) =
      ((I.card : ℝ) ^ d) / (Nat.factorial d : ℝ) := by
    intro I d hd
    classical
    let fα : Idx → Edge m →₀ ℕ := fun α =>
      Finsupp.onFinset (Finset.univ : Finset (Edge m))
        (fun e => (α.1 e).val) (fun e _ => by simp)
    have hfα_apply : ∀ (α : Idx) (e : Edge m),
        fα α e = (α.1 e).val := by
      intro α e
      simp [fα, Finsupp.onFinset_apply]
    have hfα_sum : ∀ α : Idx,
        (fα α).sum (fun _ n => n) = dα α := by
      intro α
      rw [Finsupp.sum_fintype]
      · simp [dα, hfα_apply]
      · intro e
        rfl
    have hfα_fun : ∀ α : Idx,
        (∑ e : Edge m, fα α e) = dα α := by
      intro α
      calc
        (∑ e : Edge m, fα α e) = (fα α).sum (fun _ n => n) := by
          rw [Finsupp.sum_fintype]
          intro e
          rfl
        _ = dα α := hfα_sum α
    rw [← Finset.sum_filter]
    refine Eq.trans (Finset.sum_bij
      (s := (Finset.univ : Finset Idx).filter
        (fun α => dα α = d ∧
          ∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I))
      (t := I.sym d)
      (f := fun α => (1 : ℝ) / w α)
      (g := fun k : Sym (Edge m) d =>
        (((k : Multiset (Edge m)).multinomial : ℝ) /
          (Nat.factorial d : ℝ)))
      (fun α hα =>
        Sym.mk (Finsupp.toMultiset (fα α)) (by
          have hcond := (Finset.mem_filter.mp hα).2
          have hcard : (Finsupp.toMultiset (fα α)).card = d := by
            rw [Finsupp.card_toMultiset]
            have hs := hfα_sum α
            simpa [hcond.1] using hs
          exact hcard))
      ?_ ?_ ?_ ?_) ?_
    · intro α hα
      rw [Finset.mem_sym_iff]
      intro a ha
      have hcond := (Finset.mem_filter.mp hα).2
      have hcountpos : 0 < Multiset.count a (Finsupp.toMultiset (fα α)) :=
        Multiset.count_pos.mpr ha
      have hcount : Multiset.count a (Finsupp.toMultiset (fα α)) =
          fα α a := by
        rw [← Multiset.toFinsupp_apply, Finsupp.toMultiset_toFinsupp]
      have hne : (α.1 a).val ≠ 0 := by
        rw [← hfα_apply α a, ← hcount]
        exact Nat.ne_of_gt hcountpos
      exact hcond.2 a hne
    · intro α₁ h₁ α₂ h₂ heq
      apply Subtype.ext
      apply funext
      intro e
      apply Fin.ext
      have hm : Finsupp.toMultiset (fα α₁) =
          Finsupp.toMultiset (fα α₂) := by
        have := congrArg
          (fun k : Sym (Edge m) d => (k : Multiset (Edge m))) heq
        simpa using this
      have hf : fα α₁ = fα α₂ := by
        have := congrArg Multiset.toFinsupp hm
        simpa [Finsupp.toMultiset_toFinsupp] using this
      have := congrArg (fun f : Edge m →₀ ℕ => f e) hf
      simpa [hfα_apply] using this
    · intro b hb
      let f : Edge m →₀ ℕ := Multiset.toFinsupp (b : Multiset (Edge m))
      have hbI : ∀ a ∈ (b : Multiset (Edge m)), a ∈ I :=
        (Finset.mem_sym_iff.mp hb)
      have hcard : (b : Multiset (Edge m)).card = d := b.2
      have hf_apply : ∀ e : Edge m,
          f e = Multiset.count e (b : Multiset (Edge m)) := by
        intro e
        exact Multiset.toFinsupp_apply _ _
      have hleD : ∀ e : Edge m, f e ≤ D := by
        intro e
        have hle : f e ≤ d := by
          rw [hf_apply e]
          exact (Multiset.count_le_card e (b : Multiset (Edge m))).trans
            (le_of_eq hcard)
        exact hle.trans hd
      have hf_sum : (∑ e : Edge m, f e) = d := by
        calc
          (∑ e : Edge m, f e) = f.sum (fun _ n => n) := by
            rw [Finsupp.sum_fintype]
            intro e
            rfl
          _ = (Finsupp.toMultiset f).card := by
            rw [Finsupp.card_toMultiset]
            rfl
          _ = (b : Multiset (Edge m)).card := by
            rw [show f = Multiset.toFinsupp (b : Multiset (Edge m)) from rfl,
              Multiset.toFinsupp_toMultiset]
          _ = d := hcard
      let α : Idx := ⟨fun e => ⟨f e, Nat.lt_succ_of_le (hleD e)⟩, by
        change (∑ e : Edge m, f e) ≤ D
        rw [hf_sum]
        exact hd⟩
      have hαmem : α ∈ (Finset.univ : Finset Idx).filter
          (fun α => dα α = d ∧
            ∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        constructor
        · change (∑ e : Edge m, f e) = d
          exact hf_sum
        · intro e hne
          have hpos : 0 < f e := Nat.pos_of_ne_zero hne
          have hcountpos : 0 < Multiset.count e (b : Multiset (Edge m)) := by
            rw [← hf_apply e]
            exact hpos
          exact hbI e (Multiset.count_pos.mp hcountpos)
      refine ⟨α, hαmem, ?_⟩
      apply Sym.ext
      change Finsupp.toMultiset (fα α) = (b : Multiset (Edge m))
      have hfα_eq_f : fα α = f := by
        apply Finsupp.ext
        intro e
        rw [hfα_apply α e]
      rw [hfα_eq_f]
      exact Multiset.toFinsupp_toMultiset (b : Multiset (Edge m))
    · intro α hα
      have hcond := (Finset.mem_filter.mp hα).2
      have hwne : w α ≠ 0 := ne_of_gt (hw_pos α)
      have hdne : (Nat.factorial d : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero d
      have hM_eq : Multiset.multinomial (Finsupp.toMultiset (fα α)) =
          (Finsupp.toMultiset (fα α)).toFinsupp.multinomial := by
        rfl
      have hM_eq' : Multiset.multinomial (Finsupp.toMultiset (fα α)) =
          Nat.multinomial (fα α).support (fun e => fα α e) := by
        rw [hM_eq, Finsupp.toMultiset_toFinsupp, Finsupp.multinomial_eq]
      have hspec := Nat.multinomial_spec (fα α).support (fun e => fα α e)
      have hprod : (∏ e ∈ (fα α).support, (fα α e).factorial) =
          ∏ e : Edge m, (α.1 e).val.factorial := by
        calc
          (∏ e ∈ (fα α).support, (fα α e).factorial)
              = ∏ e ∈ (fα α).support, (α.1 e).val.factorial := by
                apply Finset.prod_congr rfl
                intro e _
                rw [hfα_apply]
          _ = ∏ e : Edge m, (α.1 e).val.factorial := by
                apply Finset.prod_subset (Finset.subset_univ (fα α).support)
                intro x _ hx
                have hx0 : fα α x = 0 := by
                  by_contra h
                  exact hx (Finsupp.mem_support_iff.mpr h)
                have hxval : (α.1 x).val = 0 := by
                  rw [← hfα_apply α x, hx0]
                simp [hxval]
      have hsumfac : (∑ e ∈ (fα α).support, fα α e).factorial =
          Nat.factorial d := by
        have hsum_eq : (∑ e ∈ (fα α).support, fα α e) = d := by
          have h := hfα_sum α
          rw [hcond.1] at h
          simpa only [Finsupp.sum] using h
        rw [hsum_eq]
      have hMnat : Multiset.multinomial (Finsupp.toMultiset (fα α)) =
          Nat.multinomial (fα α).support (fun e => fα α e) := hM_eq'
      have hMw_nat : (∏ e ∈ (fα α).support, (fα α e).factorial) *
          Nat.multinomial (fα α).support (fun e => fα α e) =
            Nat.factorial d := by
        rw [hspec, hsumfac]
      have hprodR : (∏ e ∈ (fα α).support,
            (((fα α e).factorial : ℕ) : ℝ)) =
          ∏ e : Edge m, (((α.1 e).val.factorial : ℕ) : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hprod
        push_cast at this
        simpa using this
      have hMw : w α *
          (Nat.multinomial (fα α).support (fun e => fα α e) : ℝ) =
            (Nat.factorial d : ℝ) := by
        have hcast := congrArg (fun n : ℕ => (n : ℝ)) hMw_nat
        push_cast at hcast
        rw [hprodR] at hcast
        simpa [w] using hcast
      have hMw' : w α *
          (Multiset.multinomial (Finsupp.toMultiset (fα α)) : ℝ) =
            (Nat.factorial d : ℝ) := by
        simpa [hM_eq'] using hMw
      change (1 : ℝ) / w α =
        (Multiset.multinomial (Finsupp.toMultiset (fα α)) : ℝ) /
          (Nat.factorial d : ℝ)
      field_simp [hwne, hdne]
      exact hMw'.symm
    · have hpow : ((I.card : ℝ) ^ d) =
          ∑ k ∈ I.sym d, (((k : Multiset (Edge m)).multinomial : ℝ)) := by
        have := Finset.sum_pow (s := I) (x := fun _ : Edge m => (1 : ℝ)) d
        simpa using this
      rw [← Finset.sum_div]
      rw [hpow]
  let Iset : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Finset (Edge m) :=
    fun π π' => (cliqueEdges m k π ∩ cliqueEdges m k π').toFinset
  let suppPair : Idx → Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Prop :=
    fun α π π' => ∀ e : Edge m, (α.1 e).val ≠ 0 →
      e ∈ cliqueEdges m k π ∩ cliqueEdges m k π'
  have hpair_sum :
      ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
        ∑ α : Idx, ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * dα α)) / w α) *
            (if suppPair α π π' then (1 : ℝ) else 0) := by
    rw [hnorm_avg]
    apply Finset.sum_congr rfl
    intro α _
    rw [hN_sq α]
    calc
      ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            μ ^ (2 * dα α)) * 
          (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
            if suppPair α π π' then (1 : ℝ) else 0)) / w α
          = ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * dα α)) / w α) *
            (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              if suppPair α π π' then (1 : ℝ) else 0) := by ring
      _ = ∑ π : Equiv.Perm (Fin m),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * dα α)) / w α) *
              (∑ π' : Equiv.Perm (Fin m),
                if suppPair α π π' then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * dα α)) / w α) *
              (if suppPair α π π' then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro π _
            rw [Finset.mul_sum]
  have hswap1 :
      (∑ α : Idx, ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            μ ^ (2 * dα α)) / w α) *
          (if suppPair α π π' then (1 : ℝ) else 0)) =
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m), ∑ α : Idx,
        ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            μ ^ (2 * dα α)) / w α) *
          (if suppPair α π π' then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.sum_comm]
  have hpair_inner : ∀ (π π' : Equiv.Perm (Fin m)),
      (∑ α : Idx,
        ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            μ ^ (2 * dα α)) / w α) *
          (if suppPair α π π' then (1 : ℝ) else 0)) =
      ∑ d ∈ Finset.range (D + 1),
        (((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ * μ ^ (2 * d)) *
          (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ)) := by
    intro π π'
    let I : Finset (Edge m) := Iset π π'
    let gα : Idx → ℝ := fun α =>
      ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
          μ ^ (2 * dα α)) / w α) *
        (if suppPair α π π' then (1 : ℝ) else 0)
    have hsupp_iff : ∀ α : Idx,
        suppPair α π π' ↔
          (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I) := by
      intro α
      simp [suppPair, I, Iset, Set.mem_toFinset]
    have hpart : ∀ α : Idx, gα α =
        ∑ d ∈ Finset.range (D + 1),
          if dα α = d then gα α else 0 := by
      intro α
      have hdmem : dα α ∈ Finset.range (D + 1) := by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (by simpa [dα] using α.2)
      have hsum := Finset.sum_ite_eq (s := Finset.range (D + 1))
        (a := dα α) (b := fun _ => gα α)
      rw [if_pos hdmem] at hsum
      exact hsum.symm
    calc
      (∑ α : Idx, gα α)
          = ∑ α : Idx, ∑ d ∈ Finset.range (D + 1),
              if dα α = d then gα α else 0 := by
            apply Finset.sum_congr rfl
            intro α _
            exact hpart α
      _ = ∑ d ∈ Finset.range (D + 1), ∑ α : Idx,
            if dα α = d then gα α else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ d ∈ Finset.range (D + 1),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * d)) *
              (((I.card : ℝ) ^ d) / (Nat.factorial d : ℝ))) := by
            apply Finset.sum_congr rfl
            intro d hdmem
            have hdD : d ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hdmem)
            have hpt : ∀ α : Idx,
                (if dα α = d then gα α else 0) =
                  ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                      μ ^ (2 * d)) *
                    (if dα α = d ∧
                        (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I)
                      then (1 : ℝ) / w α else 0)) := by
              intro α
              by_cases h1 : dα α = d
              · by_cases h2 : ∀ e : Edge m,
                    (α.1 e).val ≠ 0 → e ∈ I
                · have hp : suppPair α π π' := (hsupp_iff α).mpr h2
                  have hg : gα α =
                      ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                          μ ^ (2 * dα α)) / w α) := by
                    simp [gα, hp]
                  rw [if_pos h1, hg, if_pos ⟨h1, h2⟩, h1]
                  ring
                · have hp : ¬ suppPair α π π' :=
                    fun hp => h2 ((hsupp_iff α).mp hp)
                  have hnot : ¬ (dα α = d ∧
                      ∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I) :=
                    fun h => h2 h.2
                  have hg0 : gα α = 0 := by simp [gα, hp]
                  rw [if_pos h1, hg0, if_neg hnot]
                  simp
              · have hnot : ¬ (dα α = d ∧
                    ∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I) :=
                  fun h => h1 h.1
                rw [if_neg h1, if_neg hnot]
                simp
            have hsum_d :
                (∑ α : Idx, if dα α = d then gα α else 0) =
                  ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                      μ ^ (2 * d)) *
                    (∑ α : Idx,
                      if dα α = d ∧
                          (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I)
                        then (1 : ℝ) / w α else 0)) := by
              calc
                (∑ α : Idx, if dα α = d then gα α else 0)
                    = ∑ α : Idx,
                        ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                            μ ^ (2 * d)) *
                          (if dα α = d ∧
                              (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I)
                            then (1 : ℝ) / w α else 0)) := by
                      apply Finset.sum_congr rfl
                      intro α _
                      exact hpt α
                _ = ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                        μ ^ (2 * d)) *
                      (∑ α : Idx,
                        if dα α = d ∧
                            (∀ e : Edge m, (α.1 e).val ≠ 0 → e ∈ I)
                          then (1 : ℝ) / w α else 0)) := by
                      rw [Finset.mul_sum]
            rw [hsum_d, hMulti I d hdD]
  have hswap2 :
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        ∑ d ∈ Finset.range (D + 1),
          ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ * μ ^ (2 * d)) *
            (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ)))) =
      (∑ d ∈ Finset.range (D + 1),
        ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ * μ ^ (2 * d)) *
            (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ)))) := by
    calc
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        ∑ d ∈ Finset.range (D + 1),
          ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ * μ ^ (2 * d)) *
            (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))))
          = ∑ π : Equiv.Perm (Fin m), ∑ d ∈ Finset.range (D + 1),
              ∑ π' : Equiv.Perm (Fin m),
                ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                    μ ^ (2 * d)) *
                  (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))) := by
            apply Finset.sum_congr rfl
            intro π _
            rw [Finset.sum_comm]
      _ = ∑ d ∈ Finset.range (D + 1),
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                  μ ^ (2 * d)) *
                (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))) := by
            rw [Finset.sum_comm]
  calc
    ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m)
        = ∑ α : Idx, ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                μ ^ (2 * dα α)) / w α) *
              (if suppPair α π π' then (1 : ℝ) else 0) := hpair_sum
    _ = ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m), ∑ α : Idx,
          ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              μ ^ (2 * dα α)) / w α) *
            (if suppPair α π π' then (1 : ℝ) else 0) := hswap1
    _ = ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          ∑ d ∈ Finset.range (D + 1),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                μ ^ (2 * d)) *
              (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))) := by
          apply Finset.sum_congr rfl
          intro π _
          apply Finset.sum_congr rfl
          intro π' _
          exact hpair_inner π π'
    _ = ∑ d ∈ Finset.range (D + 1),
          ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
            ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                μ ^ (2 * d)) *
              (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))) := hswap2
    _ = ∑ d ∈ Finset.range (D + 1),
          (μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
            ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ) ^ d) := by
          apply Finset.sum_congr rfl
          intro d _
          calc
            (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              ((((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                  μ ^ (2 * d)) *
                (((Iset π π').card : ℝ) ^ d / (Nat.factorial d : ℝ))))
                = ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                    (((μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
                        ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹) *
                      (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard :
                        ℝ) ^ d)) := by
                  apply Finset.sum_congr rfl
                  intro π _
                  apply Finset.sum_congr rfl
                  intro π' _
                  have hcardI : (Iset π π').card =
                      (cliqueEdges m k π ∩ cliqueEdges m k π').ncard := by
                    simpa [Iset] using
                      (Set.ncard_eq_toFinset_card'
                        (cliqueEdges m k π ∩ cliqueEdges m k π')).symm
                  rw [hcardI]
                  ring
            _ = (μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
                  ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                  (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ) ^ d) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro π _
                  rw [Finset.mul_sum]
  /- @proof-region region.target-node.session.972cd24047d68c10 end -/

end Statlib.Imported

