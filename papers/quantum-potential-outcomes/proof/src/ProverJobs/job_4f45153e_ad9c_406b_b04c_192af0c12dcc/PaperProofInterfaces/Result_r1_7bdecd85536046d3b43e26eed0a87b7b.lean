import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.ProvedNodes
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

theorem Worst_case_identified_set_width {d m : ℕ} (hd : 0 < d)
    {R : Type*} [Fintype R] {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    (M : (r : R) → Y r → WidthMatrix d)
    (hPos : ∀ (r : R) (y : Y r), (M r y).PosSemidef)
    (hSum : ∀ r : R, (∑ y : Y r, M r y) = (1 : WidthMatrix d))
    (E : Fin m → WidthMatrix d) (observed : Fin m → Sigma Y)
    (hObserved : ∀ j : Fin m, E j = M (observed j).1 (observed j).2)
    (hIndependent : LinearIndependent ℝ (widthGenerators E))
    (hSpan : widthDesignSpan E = widthObservedSpan M)
    (F : WidthMatrix d) (hF : F.IsHermitian) :
    worstCaseIdentifiedWidth E F = (2 : ℝ) * widthOperatorDistance F (widthDesignSpan E)
:= by
  /- @proof-region region.root.accf5a79be6b begin -/
  classical
  let S := selfAdjoint.submodule ℝ (WidthMatrix d)
  let V := widthDesignSpan E
  have hE (j : Fin m) : (E j).IsHermitian := by
    rw [hObserved]
    exact (hPos _ _).isHermitian
  have hgen (j : Option (Fin m)) : (widthGenerators E j).IsHermitian := by
    cases j with
    | none => exact Matrix.isHermitian_one
    | some j => exact hE j
  have hVS : V ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hgen j
  have hV (G : WidthMatrix d) (hG : G ∈ V) : G.IsHermitian := hVS hG
  have hgmem (j : Option (Fin m)) : widthGenerators E j ∈ V :=
    Submodule.subset_span ⟨j, rfl⟩
  have hsub (A B C : WidthMatrix d) :
      widthTracePairing A (B - C) = widthTracePairing A B - widthTracePairing A C := by
    simp only [widthTracePairing, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hsmul (a : ℝ) (A B : WidthMatrix d) :
      widthTracePairing A (a • B) = a * widthTracePairing A B := by
    simp only [widthTracePairing, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
    rfl
  have hann (H : WidthMatrix d)
      (hz : ∀ j, widthTracePairing (widthGenerators E j) H = 0) :
      ∀ G ∈ V, widthTracePairing G H = 0 := by
    let f : WidthMatrix d →ₗ[ℝ] ℝ :=
      { toFun := fun G => widthTracePairing G H
        map_add' := by
          intro A B
          simp only [widthTracePairing, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        map_smul' := by
          intro a A
          simp only [widthTracePairing, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]
          rfl }
    have hf : V ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hz j
    intro G hG
    exact hf hG
  let N : S → ℝ := fun H =>
    ∑ i : Fin d, |(show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues i|
  let P : ℝ → Set ℝ := fun r => (fun H : S => |widthTracePairing F (H : WidthMatrix d)|) ''
    {H : S | N H ≤ r ∧ ∀ G ∈ V, widthTracePairing G (H : WidthMatrix d) = 0}
  have hdist : widthOperatorDistance F V = sSup (P 1) :=
    width_distance_dual_343744ca hd F hF V hV
  have hPairs := width_fibers_to_pairs_14a88f11 hd E F
  have hP2 : IsLUB (P 2) (worstCaseIdentifiedWidth E F) := by
    convert hPairs using 1
    ext w
    constructor
    · rintro ⟨H, ⟨hN, hAnn⟩, rfl⟩
      have hH : (H : WidthMatrix d).IsHermitian := H.property
      have hre : (Matrix.trace (H : WidthMatrix d)).re = 0 := by
        have h := hAnn 1 (hgmem none)
        simpa only [widthTracePairing, one_mul] using h
      have htr : Matrix.trace (H : WidthMatrix d) = 0 := by
        have ht : Matrix.trace (H : WidthMatrix d) =
            ((∑ i : Fin d, hH.eigenvalues i : ℝ) : ℂ) :=
          hH.trace_eq_sum_eigenvalues.trans (Complex.ofReal_sum _ _).symm
        rw [ht, Complex.ofReal_re] at hre
        rw [ht, hre]
        norm_cast
      obtain ⟨rho, hrho, sigma, hsigma, heq⟩ :=
        (width_density_differences_5e3241fb hd H hH).mpr ⟨htr, hN⟩
      refine ⟨rho, sigma, hrho, hsigma, ?_, ?_⟩
      · funext j
        have hj := hAnn (E j) (hgmem (some j))
        rw [← heq, hsub] at hj
        exact sub_eq_zero.mp hj
      · rw [heq]
    · rintro ⟨rho, sigma, hrho, hsigma, hm, rfl⟩
      have hH : (rho - sigma).IsHermitian := hrho.1.isHermitian.sub hsigma.1.isHermitian
      let H : S := ⟨rho - sigma, hH⟩
      have hh := (width_density_differences_5e3241fb hd (rho - sigma) hH).mp
        ⟨rho, hrho, sigma, hsigma, rfl⟩
      refine ⟨H, ⟨hh.2, hann (rho - sigma) ?_⟩, rfl⟩
      intro j
      cases j with
      | none => simp [widthGenerators, widthTracePairing, hh.1]
      | some j =>
        have hj : widthTracePairing (E j) rho = widthTracePairing (E j) sigma := congrFun hm j
        simp only [widthGenerators, hsub, hj, sub_self]
  have hscale (a : ℝ) (H : S) : N (a • H) = |a| * N H := by
    have hH : (H : WidthMatrix d).IsHermitian := H.property
    have hA : (a • (H : WidthMatrix d)).IsHermitian := (a • H).property
    let U : WidthMatrix d := hH.eigenvectorUnitary
    let e : Fin d → ℂ := fun i => (hH.eigenvalues i : ℂ)
    have hspec : (H : WidthMatrix d) = U * Matrix.diagonal e * star U := by
      simpa only [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hdiag : a • (H : WidthMatrix d) = U * Matrix.diagonal (a • e) * star U := by
      calc
        a • (H : WidthMatrix d) = a • (U * Matrix.diagonal e * star U) :=
          congrArg (a • ·) hspec
        _ = _ := by simp only [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
    have hp : (a • (H : WidthMatrix d)).charpoly = (Matrix.diagonal (a • e)).charpoly := by
      rw [hdiag, Matrix.charpoly_mul_comm (U * Matrix.diagonal (a • e)), ← mul_assoc,
        hU, one_mul]
    have hroots : Multiset.map (fun i : Fin d => (hA.eigenvalues i : ℂ)) Finset.univ.val =
        Multiset.map (a • e) Finset.univ.val := by
      calc
        _ = (a • (H : WidthMatrix d)).charpoly.roots :=
          hA.roots_charpoly_eq_eigenvalues.symm
        _ = _ := by
          rw [hp, Matrix.charpoly_diagonal]
          change (Multiset.map (fun i : Fin d => Polynomial.X - Polynomial.C ((a • e) i))
            Finset.univ.val).prod.roots = _
          simpa only [Multiset.map_map, Function.comp_def] using
            Polynomial.roots_multiset_prod_X_sub_C (Multiset.map (a • e) Finset.univ.val)
    have hs := congrArg (fun s : Multiset ℂ => (s.map (fun z => |z.re|)).sum) hroots
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hs
    change (∑ i : Fin d, |hA.eigenvalues i|) = ∑ i : Fin d, |((a • e) i).re| at hs
    change (∑ i : Fin d, |hA.eigenvalues i|) = |a| * ∑ i : Fin d, |hH.eigenvalues i|
    rw [hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change |(a • (hH.eigenvalues i : ℂ)).re| = _
    rw [Complex.smul_re, Complex.ofReal_re]
    exact abs_mul _ _
  have htransport (a r x : ℝ) (hx : x ∈ P r) : |a| * x ∈ P (|a| * r) := by
    rcases hx with ⟨H, ⟨hN, hAnn⟩, rfl⟩
    refine ⟨a • H, ⟨?_, ?_⟩, ?_⟩
    · change N (a • H) ≤ |a| * r
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hN (abs_nonneg a)
    · intro G hG
      change widthTracePairing G (a • (H : WidthMatrix d)) = 0
      rw [hsmul, hAnn G hG, mul_zero]
    · change |widthTracePairing F (a • (H : WidthMatrix d))| = _
      rw [hsmul, abs_mul]
  have hP1 : IsLUB (P 1) (worstCaseIdentifiedWidth E F / 2) := by
    constructor
    · intro x hx
      have hy : 2 * x ∈ P 2 := by
        simpa using htransport 2 1 x hx
      have hle := hP2.1 hy
      change x ≤ worstCaseIdentifiedWidth E F / 2
      linarith
    · intro b hb
      have hb' : 2 * b ∈ upperBounds (P 2) := by
        intro x hx
        have hy : (1 / 2 : ℝ) * x ∈ P 1 := by
          convert htransport (1 / 2) 2 x hx using 1 <;> norm_num
        have hle := hb hy
        change x ≤ 2 * b
        linarith
      have hle := hP2.2 hb'
      change worstCaseIdentifiedWidth E F / 2 ≤ b
      linarith
  have hne : (P 1).Nonempty := by
    refine ⟨_, (0 : S), ⟨?_, ?_⟩, rfl⟩
    · change N (0 : S) ≤ 1
      have hz : (0 : WidthMatrix d).IsHermitian := (0 : S).property
      have he := hz.eigenvalues_eq_zero_iff.mpr rfl
      change (∑ i : Fin d, |hz.eigenvalues i|) ≤ 1
      simp [he]
    · intro G hG
      change widthTracePairing G 0 = 0
      simp [widthTracePairing]
  have hh := hdist.trans (hP1.csSup_eq hne)
  change widthOperatorDistance F (widthDesignSpan E) = _ at hh
  linarith
  /- @proof-region region.root.accf5a79be6b end -/

end Statlib.Imported

