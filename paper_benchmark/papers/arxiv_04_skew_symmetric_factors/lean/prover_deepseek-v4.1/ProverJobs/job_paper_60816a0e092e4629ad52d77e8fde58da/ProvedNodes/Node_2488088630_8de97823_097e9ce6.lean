import Lean
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Vocabulary
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Base

namespace PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem skew_hermitian_norm_eigenvalue_8de97823 : ∀ {Ω : Type*} (δ : ℕ → ℕ → Ω → ℝ) (n : ℕ) (hn : 1 ≤ n) (ω : Ω),
    let M : Matrix (Fin n) (Fin n) ℂ := hermitianNoiseMatrix δ n ω
    let eig : Set ℂ :=
      {μ : ℂ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ M.mulVec v = μ • v}
    let eigR : Set ℝ := {r : ℝ | (r : ℂ) ∈ eig}
    let absEig : Set ℝ := {a : ℝ | ∃ r ∈ eigR, a = |r|}
    M.IsHermitian ∧
    M.map (starRingEnd ℂ) = -M ∧
    (∀ μ ∈ eig, ∃ r : ℝ, μ = (r : ℂ)) ∧
    (∀ μ ∈ eig, -μ ∈ eig) ∧
    0 ≤ sSup eigR ∧
    IsGreatest eigR (sSup eigR) ∧
    IsGreatest absEig (sSup eigR) ∧
    matrixSpectralNorm M = sSup eigR := by
  /- @proof-region region.target-node.session.ec9585dbad0e5887 begin -/
  intro Ω δ n hn ω
  dsimp only
  set M : Matrix (Fin n) (Fin n) ℂ := hermitianNoiseMatrix δ n ω with hMdef
  set eig : Set ℂ :=
    {μ : ℂ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ M.mulVec v = μ • v} with heigdef
  set eigR : Set ℝ := {r : ℝ | (r : ℂ) ∈ eig} with heigRdef
  set absEig : Set ℝ := {a : ℝ | ∃ r ∈ eigR, a = |r|} with habsdef
  let S : Matrix (Fin n) (Fin n) ℝ := skewNoiseMatrix δ n ω
  let c : ℂ := Complex.I / (Real.sqrt (n : ℝ) : ℂ)
  have hS_skew : ∀ i j : Fin n, S j i = -S i j := by
    intro i j
    simp only [S, skewNoiseMatrix, Matrix.of_apply]
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
      simp [hij, hji]
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · simp [hij, hji]
      · have hijeq : (i : ℕ) = (j : ℕ) := by omega
        have hEq : i = j := Fin.ext hijeq
        simp [hij, hji, hEq]
  have hM_entry : ∀ i j : Fin n, M i j = c * (S i j : ℂ) := by
    intro i j
    simp only [M, hMdef, S, hermitianNoiseMatrix, c, Matrix.of_apply]
    ring
  have hHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply, hM_entry j i, hM_entry i j, hS_skew i j]
    simp [c, Complex.conj_I]
    ring
  have hMbar : M.map (starRingEnd ℂ) = -M := by
    ext i j
    rw [Matrix.map_apply, Matrix.neg_apply, hM_entry i j]
    simp [c, Complex.conj_I]
    ring
  have hEigRange : ∀ μ : ℂ, μ ∈ eig ↔ ∃ j : Fin n, μ = ((hHerm.eigenvalues j : ℝ) : ℂ) := by
    intro μ
    constructor
    · intro hμ
      rcases hμ with ⟨v, hvne, hv⟩
      have hHE : Module.End.HasEigenvalue M.mulVecLin μ := by
        rw [Module.End.hasEigenvalue_iff]
        intro hbot
        have hvmem : v ∈ Module.End.eigenspace M.mulVecLin μ := by
          rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
          exact hv
        have hvbot : v ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
          simpa [hbot] using hvmem
        exact hvne (by simpa using hvbot)
      have hroot : M.charpoly.IsRoot μ := by
        have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly M.mulVecLin μ).mp hHE
        simpa [Matrix.charpoly_mulVecLin] using hr
      have hchar_ne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
      have hmemroots : μ ∈ M.charpoly.roots :=
        (Polynomial.mem_roots hchar_ne).mpr hroot
      rw [hHerm.roots_charpoly_eq_eigenvalues] at hmemroots
      rcases (Multiset.mem_map.mp hmemroots) with ⟨j, hjmem, hjeq⟩
      exact ⟨j, hjeq.symm⟩
    · rintro ⟨j, rfl⟩
      let w : Fin n → ℂ := (hHerm.eigenvectorBasis j).ofLp
      have hnorm : ‖hHerm.eigenvectorBasis j‖ = 1 := (hHerm.eigenvectorBasis).norm_eq_one j
      have hbneq : hHerm.eigenvectorBasis j ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hwneq : w ≠ 0 := by
        intro hw
        apply hbneq
        apply WithLp.ofLp_injective
        simpa [w] using hw
      refine ⟨w, hwneq, ?_⟩
      have hmul := hHerm.mulVec_eigenvectorBasis j
      rw [hmul]
      ext i
      simp [w, Complex.real_smul]
  have hRealEig : ∀ μ ∈ eig, ∃ r : ℝ, μ = (r : ℂ) := by
    intro μ hμ
    rcases (hEigRange μ).mp hμ with ⟨j, hj⟩
    exact ⟨hHerm.eigenvalues j, hj⟩
  have hbar_ij : ∀ i j : Fin n, star (M i j) = -M i j := by
    intro i j
    have hij := congrFun (congrFun hMbar i) j
    simpa using hij
  have hNegEig : ∀ μ ∈ eig, -μ ∈ eig := by
    intro μ hμ
    rcases hμ with ⟨v, hvne, hv⟩
    rcases hRealEig μ ⟨v, hvne, hv⟩ with ⟨r, hr⟩
    let w : Fin n → ℂ := fun i => star (v i)
    have hwne : w ≠ 0 := by
      intro hw
      apply hvne
      funext i
      have hw_i := congrFun hw i
      simpa [w] using hw_i
    refine ⟨w, hwne, ?_⟩
    funext i
    have hvi : ∑ j : Fin n, M i j * v j = μ * v i := by
      have hi := congrFun hv i
      simpa [Matrix.mulVec] using hi
    have hμstar : star μ = μ := by
      rw [hr]
      simp
    calc
      (M.mulVec w) i = ∑ j : Fin n, M i j * star (v j) := rfl
      _ = ∑ j : Fin n, -(star (M i j) * star (v j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hbar_ij i j]
        ring
      _ = -∑ j : Fin n, star (M i j) * star (v j) := by
        rw [Finset.sum_neg_distrib]
      _ = -star (∑ j : Fin n, M i j * v j) := by
        congr 1
        simp [map_sum, map_mul]
      _ = -star (μ * v i) := by rw [hvi]
      _ = -μ * star (v i) := by
        have hsm : star (μ * v i) = star μ * star (v i) := by simp
        rw [hsm, hμstar]
        ring
      _ = ((-μ) • w) i := by
        simp [w]
  have heigR_eq : eigR = Set.range hHerm.eigenvalues := by
    ext r
    rw [heigRdef]
    simp only [Set.mem_setOf_eq]
    rw [hEigRange]
    simp [eq_comm]
  have hNonemptyEigR : eigR.Nonempty := by
    rw [heigR_eq]
    let j0 : Fin n := ⟨0, by omega⟩
    exact ⟨hHerm.eigenvalues j0, ⟨j0, rfl⟩⟩
  have hFiniteEigR : eigR.Finite := by
    rw [heigR_eq]
    exact Set.finite_range hHerm.eigenvalues
  have hBddAboveEigR : BddAbove eigR := hFiniteEigR.bddAbove
  have hGreatestEigR : IsGreatest eigR (sSup eigR) :=
    hFiniteEigR.isClosed.isGreatest_csSup hNonemptyEigR hBddAboveEigR
  have hSymmEigR : ∀ r ∈ eigR, -r ∈ eigR := by
    intro r hr
    rw [heigRdef] at hr ⊢
    have hneg := hNegEig (r : ℂ) hr
    simpa using hneg
  have hNonneg : 0 ≤ sSup eigR := by
    have hmem : -sSup eigR ∈ eigR := hSymmEigR (sSup eigR) hGreatestEigR.1
    have hle : -sSup eigR ≤ sSup eigR := hGreatestEigR.2 hmem
    linarith
  have hGreatestAbs : IsGreatest absEig (sSup eigR) := by
    refine ⟨?_, ?_⟩
    · rw [habsdef]
      exact ⟨sSup eigR, hGreatestEigR.1, (abs_of_nonneg hNonneg).symm⟩
    · intro a ha
      rw [habsdef] at ha
      rcases ha with ⟨r, hr, rfl⟩
      rcases le_total 0 r with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact hGreatestEigR.2 hr
      · rw [abs_of_nonpos hneg]
        exact hGreatestEigR.2 (hSymmEigR r hr)
  refine ⟨hHerm, hMbar, hRealEig, hNegEig, hNonneg, hGreatestEigR, hGreatestAbs, ?_⟩
  let B : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := hHerm.eigenvectorBasis
  let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M
  let L : ℝ := sSup eigR
  have hT_B : ∀ j : Fin n, T (B j) = ((hHerm.eigenvalues j : ℝ) : ℂ) • B j := by
    intro j
    apply WithLp.ofLp_injective
    change ((((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M) (B j)).ofLp =
      (((hHerm.eigenvalues j : ℝ) : ℂ) • B j).ofLp)
    rw [Matrix.ofLp_toEuclideanCLM]
    change M.mulVec (hHerm.eigenvectorBasis j).ofLp = (((hHerm.eigenvalues j : ℝ) : ℂ) • B j).ofLp
    rw [hHerm.mulVec_eigenvectorBasis j]
    ext i
    simp [B, Complex.real_smul]
  have hUpper : ‖T‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound
    · exact hNonneg
    · intro x
      let c : EuclideanSpace ℂ (Fin n) := B.repr x
      have hc_norm : ‖c‖ = ‖x‖ := B.repr.norm_map x
      have hTx_decomp : T x = ∑ i, (c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ)) • B i := by
        conv_lhs => rw [← B.sum_repr x]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, hT_B i, smul_smul]
      have hcoord : (B.repr (T x)).ofLp =
          fun i => c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ) := by
        rw [hTx_decomp, map_sum]
        funext i
        simp only [map_smul, OrthonormalBasis.repr_self]
        rw [WithLp.ofLp_sum]
        simp only [WithLp.ofLp_smul, EuclideanSpace.ofLp_single, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have hsingle : (Pi.single b (1 : ℂ) : Fin n → ℂ) i = 0 := by
            by_cases h : i = b
            · exact (hb h.symm).elim
            · simp [Pi.single, Function.update, h]
          rw [hsingle, mul_zero]
        · intro hnot
          simp at hnot
      have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖c.ofLp i‖ ^ 2 := by
        rw [← hc_norm]
        exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) c
      have hTx_sq : ‖T x‖ ^ 2 =
          ∑ i : Fin n, ‖c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ)‖ ^ 2 := by
        have hnorm_repr : ‖B.repr (T x)‖ = ‖T x‖ := B.repr.norm_map (T x)
        rw [← hnorm_repr]
        have hpar := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) (B.repr (T x))
        rw [hpar, hcoord]
      have hlam_abs : ∀ i : Fin n, |hHerm.eigenvalues i| ≤ L := by
        intro i
        have hmem : |hHerm.eigenvalues i| ∈ absEig := by
          rw [habsdef]
          exact ⟨hHerm.eigenvalues i, by rw [heigR_eq]; exact ⟨i, rfl⟩, rfl⟩
        exact hGreatestAbs.2 hmem
      have hterm : ∀ i : Fin n,
          ‖c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ)‖ ^ 2 ≤
            L ^ 2 * ‖c.ofLp i‖ ^ 2 := by
        intro i
        rw [norm_mul, Complex.norm_real]
        have hlam2 : |hHerm.eigenvalues i| ^ 2 ≤ L ^ 2 := by
          nlinarith [abs_nonneg (hHerm.eigenvalues i), hNonneg, hlam_abs i]
        have hc2 : 0 ≤ ‖c.ofLp i‖ ^ 2 := sq_nonneg _
        calc
          (‖c.ofLp i‖ * |hHerm.eigenvalues i|) ^ 2
              = ‖c.ofLp i‖ ^ 2 * |hHerm.eigenvalues i| ^ 2 := by ring
          _ ≤ ‖c.ofLp i‖ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hlam2 hc2
          _ = L ^ 2 * ‖c.ofLp i‖ ^ 2 := by ring
      have hsum : ∑ i : Fin n, ‖c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ)‖ ^ 2
          ≤ L ^ 2 * ‖x‖ ^ 2 := by
        calc
          ∑ i : Fin n, ‖c.ofLp i * ((hHerm.eigenvalues i : ℝ) : ℂ)‖ ^ 2
              ≤ ∑ i : Fin n, L ^ 2 * ‖c.ofLp i‖ ^ 2 :=
                Finset.sum_le_sum (fun i _ => hterm i)
          _ = L ^ 2 * ∑ i : Fin n, ‖c.ofLp i‖ ^ 2 := by rw [Finset.mul_sum]
          _ = L ^ 2 * ‖x‖ ^ 2 := by rw [← hx_sq]
      have hsq : ‖T x‖ ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 := by
        rw [hTx_sq]
        exact hsum
      have hbnonneg : 0 ≤ L * ‖x‖ := mul_nonneg hNonneg (norm_nonneg x)
      have hsquare : ‖T x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
        rw [mul_pow]
        exact hsq
      exact (sq_le_sq₀ (norm_nonneg (T x)) hbnonneg).mp hsquare
  have hLower : L ≤ ‖T‖ := by
    have hmem : L ∈ Set.range hHerm.eigenvalues := by
      rw [← heigR_eq]
      exact hGreatestEigR.1
    rcases hmem with ⟨jL, hjL⟩
    have hB1 : ‖B jL‖ = 1 := B.norm_eq_one jL
    have hTnorm : ‖T (B jL)‖ = L := by
      rw [hT_B jL]
      have hcoef : ((hHerm.eigenvalues jL : ℝ) : ℂ) = (L : ℂ) := by rw [hjL]
      rw [hcoef, norm_smul]
      have hLnonneg : 0 ≤ L := hNonneg
      have hLnorm : ‖(L : ℂ)‖ = L := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLnonneg]
      rw [hLnorm, hB1, mul_one]
    calc
      L = ‖T (B jL)‖ := hTnorm.symm
      _ ≤ ‖T‖ * ‖B jL‖ := ContinuousLinearMap.le_opNorm T (B jL)
      _ = ‖T‖ := by rw [hB1, mul_one]
  change ‖T‖ = L
  exact le_antisymm hUpper hLower
  /- @proof-region region.target-node.session.ec9585dbad0e5887 end -/

end Statlib.Imported

