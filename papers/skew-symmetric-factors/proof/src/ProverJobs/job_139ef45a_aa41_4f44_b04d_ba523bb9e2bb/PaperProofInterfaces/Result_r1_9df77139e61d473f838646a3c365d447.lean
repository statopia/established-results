import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_3_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (sigma : ℝ) (hSigma : 0 < sigma)
    (eps : SkewSpikeNoiseIndex → Ω → ℝ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (eps p) μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hVariance : ∀ p : SkewSpikeNoiseIndex, variance (eps p) μ = sigma ^ 2)
    (hFourth : ∀ p : SkewSpikeNoiseIndex, Integrable (fun ω => (eps p ω) ^ (4 : ℕ)) μ)
    (r : ℕ) (theta : Fin r → ℝ) (hOrder : Antitone theta)
    (hPositive : ∀ j : Fin r, 0 < theta j)
    (u v : (n : ℕ) → Fin r → EuclideanSpace ℝ (Fin n))
    (hOrthonormal : ∀ n : ℕ, 2 * r ≤ n →
      Orthonormal ℝ (fun p : Fin r × Bool => if p.2 then v n p.1 else u n p.1))
    (X : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hSkew : ∀ (n : ℕ) (ω : Ω) (a b : Fin n), X n ω b a = -X n ω a b)
    (hModel : ∀ n : ℕ, 0 < n → ∀ (ω : Ω) (a b : Fin n),
      X n ω a b = skewSpikeSignal theta (u n) (v n) a b +
        (Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω a b) :
    let m : ℕ := (Finset.univ.filter (fun j : Fin r => sigma < theta j)).card
    let eig (fromBottom : Bool) (n : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
      skewSpikeEigenvalue (X n ω) (hSkew n ω) fromBottom j
    (∀ (n j : ℕ), j < n → ∀ ω : Ω, eig true n ω j = -eig false n ω j) ∧
    (∀ᵐ ω ∂μ,
      (∀ j : Fin r, j.val < m →
        Tendsto (fun n : ℕ => eig false n ω j.val) atTop
          (𝓝 (theta j + sigma ^ 2 / theta j))) ∧
      (∀ k : ℕ, Tendsto (fun n : ℕ => eig false n ω (m + k)) atTop (𝓝 (2 * sigma))) ∧
      (∀ j : Fin r, j.val < m →
        Tendsto (fun n : ℕ => eig true n ω j.val) atTop
          (𝓝 (-(theta j + sigma ^ 2 / theta j)))) ∧
      (∀ k : ℕ, Tendsto (fun n : ℕ => eig true n ω (m + k)) atTop (𝓝 (-(2 * sigma)))))
:= by
  /- @proof-region region.root.179db33de059 begin -/
  dsimp only
  let a : Fin r → ℝ := fun j => sigma⁻¹ * theta j
  let e : SkewSpikeNoiseIndex → Ω → ℝ := fun p ω => sigma⁻¹ * eps p ω
  have hs : 0 ≤ sigma⁻¹ := by positivity
  have haOrder : Antitone a := fun _ _ hab => mul_le_mul_of_nonneg_left (hOrder hab) hs
  have haPos (j : Fin r) : 0 < a j := by
    change 0 < sigma⁻¹ * theta j
    exact mul_pos (by positivity) (hPositive j)
  have haCrit (j : Fin r) : 1 < a j ↔ sigma < theta j := by
    change 1 < sigma⁻¹ * theta j ↔ _
    rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hSigma, one_mul]
  have hm : (Finset.univ.filter fun j : Fin r => 1 < a j).card =
      (Finset.univ.filter fun j : Fin r => sigma < theta j).card := by
    congr 1
    ext j
    simp [haCrit j]
  have hmE (p : SkewSpikeNoiseIndex) : Measurable (e p) :=
    measurable_const.mul (hMeasurable p)
  have hiE : iIndepFun e μ :=
    hIndependent.comp (fun _ x => sigma⁻¹ * x) (fun _ => measurable_const.mul measurable_id)
  have hdE (p q : SkewSpikeNoiseIndex) : IdentDistrib (e p) (e q) μ μ :=
    (hIdentical p q).const_mul _
  have hmeanE (p : SkewSpikeNoiseIndex) : (∫ ω, e p ω ∂μ) = 0 := by
    simp [e, integral_const_mul, hMean p]
  have hvarE (p : SkewSpikeNoiseIndex) : variance (e p) μ = 1 := by
    change variance (fun ω => sigma⁻¹ * eps p ω) μ = 1
    rw [variance_const_mul, hVariance p, ← mul_pow, inv_mul_cancel₀ hSigma.ne']
    norm_num
  have hfourE (p : SkewSpikeNoiseIndex) : Integrable (fun ω => e p ω ^ (4 : ℕ)) μ := by
    simpa only [e, mul_pow] using (hFourth p).const_mul (sigma⁻¹ ^ (4 : ℕ))
  have hordered {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
      (g : Fin (Fintype.card (Fin n)) → ℝ) (hg : Antitone g)
      (hc : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (g i : ℂ))) :
      hB.eigenvalues₀ = g := by
    have hp : List.Pairwise (fun x y : ℝ => x ≥ y) (List.ofFn g) := by
      refine List.pairwise_iff_get.mpr (fun i j hij => ?_)
      rw [List.get_ofFn, List.get_ofFn]
      exact hg (show i.val ≤ j.val from le_of_lt hij)
    have hne : (∏ i, (Polynomial.X - Polynomial.C (g i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
    have hr := congrArg Polynomial.roots hc
    rw [Polynomial.roots_prod _ _ hne] at hr
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hr' : Multiset.map (fun z : ℂ => z.re) B.charpoly.roots =
        (List.ofFn g : Multiset ℝ) := by
      rw [hr, Multiset.map_map]
      change Multiset.map g Finset.univ.val = _
      exact Fin.univ_val_map g
    have hg' := hB.sort_roots_charpoly_eq_eigenvalues₀
    change (Multiset.map (fun z : ℂ => z.re) B.charpoly.roots).sort (fun x y => x ≥ y) = _ at hg'
    rw [hr'] at hg'
    apply List.ofFn_injective
    have hsort := Multiset.sort_eq (List.ofFn g : Multiset ℝ) (fun x y => x ≥ y)
    rw [hg'] at hsort
    apply List.Perm.eq_of_pairwise (le := fun x y : ℝ => x ≥ y)
      (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) _ hp (Multiset.coe_eq_coe.mp hsort)
    rw [← hg']
    exact Multiset.pairwise_sort _ _
  have hchar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (c : ℝ) :
      ((c : ℂ) • A).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues i : ℝ) : ℂ)) := by
    let V := hA.eigenvectorUnitary
    have hV := Unitary.star_mul_self_of_mem V.property
    have hdiag := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hdiag
    change A = (V : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star (V : Matrix (Fin n) (Fin n) ℂ) at hdiag
    have hh : (c : ℂ) • A =
        (V : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) *
          star (V : Matrix (Fin n) (Fin n) ℂ) := by
      refine (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (c : ℂ) • M) hdiag).trans ?_
      have hcd : Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) =
          (c : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
        rw [← Matrix.diagonal_smul]
        congr 1
        funext i
        exact Complex.ofReal_mul _ _
      rw [hcd, mul_smul_comm, smul_mul_assoc]
    exact (congrArg Matrix.charpoly hh).trans (by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, one_mul, Matrix.charpoly_diagonal])
  have hreflect (n j : ℕ) (hj : j < n) (ω : Ω) :
      skewSpikeEigenvalue (X n ω) (hSkew n ω) true j =
        -skewSpikeEigenvalue (X n ω) (hSkew n ω) false j := by
    let A := skewSpikeTimesI (X n ω)
    let hA := skewSpikeTimesI_isHermitian (X n ω) (hSkew n ω)
    let g (i : Fin (Fintype.card (Fin n))) := -hA.eigenvalues₀ i.rev
    have hg : Antitone g := by
      intro i k hik
      exact neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hik))
    have ht : A.transpose = (-1 : ℂ) • A := by
      ext b c
      change Complex.I * (X n ω c b : ℂ) = (-1 : ℂ) * (Complex.I * (X n ω b c : ℂ))
      rw [hSkew n ω b c, Complex.ofReal_neg]
      ring
    have hc := hchar A hA (-1)
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at hc
    rw [← ht, Matrix.charpoly_transpose] at hc
    have hprod : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (g i : ℂ)) := by
      let p : Fin n ≃ Fin (Fintype.card (Fin n)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
      refine hc.trans (Fintype.prod_equiv (p.trans Fin.revPerm) _ _ ?_)
      intro i
      simp only [Equiv.trans_apply, Fin.revPerm_apply, g, Fin.rev_rev, neg_one_mul]
      unfold Matrix.IsHermitian.eigenvalues
      rfl
    have heq := hordered A hA g hg hprod
    let i : Fin n := ⟨j, hj⟩
    let c := Fin.cast (Fintype.card_fin n).symm
    have hi : (c i).rev = c i.rev := by
      apply Fin.ext
      simp [c, Fintype.card_fin]
    have hh := congrFun heq (c i)
    change hA.eigenvalues₀ (c i) = -hA.eigenvalues₀ (c i).rev at hh
    rw [hi] at hh
    simp only [skewSpikeEigenvalue, dif_pos hj, Bool.false_eq_true, if_false, if_true]
    change hA.eigenvalues₀ (c i.rev) = -hA.eigenvalues₀ (c i)
    linarith
  refine ⟨hreflect, ?_⟩
  have htop : ∀ᵐ ω ∂μ,
      (∀ j : Fin r, j.val < (Finset.univ.filter fun j : Fin r => sigma < theta j).card →
        Tendsto (fun n => skewSpikeEigenvalue (X n ω) (hSkew n ω) false j.val) atTop
          (𝓝 (theta j + sigma ^ 2 / theta j))) ∧
      (∀ k : ℕ, Tendsto (fun n => skewSpikeEigenvalue (X n ω) (hSkew n ω) false
        ((Finset.univ.filter fun j : Fin r => sigma < theta j).card + k)) atTop
          (𝓝 (2 * sigma))) := by
    let W (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
        Matrix (Fin n) (Fin n) ℂ :=
      skewSpikeTimesI ((Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise δ n ω)
    have hW' (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
        W δ n ω = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise δ n ω) := by
      ext b c
      change Complex.I * (((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise δ n ω b c : ℝ) : ℂ) =
        ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (Complex.I * (skewSpikeNoise δ n ω b c : ℂ))
      push_cast
      ring
    have hW (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
        (W δ n ω).IsHermitian := by
      apply skewSpikeTimesI_isHermitian
      intro b c
      change (Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise δ n ω c b =
        -((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise δ n ω b c)
      by_cases hbc : b.val < c.val
      · simp [skewSpikeNoise, hbc, not_lt_of_ge hbc.le]
      by_cases hcb : c.val < b.val
      · simp [skewSpikeNoise, hbc, hcb]
      simp [skewSpikeNoise, hbc, hcb]
    let S (n : ℕ) := skewSpikeTimesI (skewSpikeSignal a (u n) (v n))
    have hS (n : ℕ) : (S n).IsHermitian := by
      apply skewSpikeTimesI_isHermitian
      intro b c
      simp only [skewSpikeSignal, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    let H (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) := W δ n ω + S n
    have hH (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
        (H δ n ω).IsHermitian := (hW δ n ω).add (hS n)
    let E (δ : SkewSpikeNoiseIndex → Ω → ℝ) (ω : Ω) (n j : ℕ) : ℝ :=
      if hj : j < n then (hH δ n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨j, hj⟩)
      else 0
    have hweyl (δ : SkewSpikeNoiseIndex → Ω → ℝ) (ω : Ω) (n j : ℕ) (hj : j < n) :
        |E e ω n j - E δ ω n j| ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W e n ω - W δ n ω)‖ := by
      have hadd : H δ n ω + (W e n ω - W δ n ω) = H e n ω := by
        dsimp only [H]
        abel
      have hh := statopia_math_node_683227645_e633a192 n (by omega) (H δ n ω)
        (W e n ω - W δ n ω) (hH δ n ω) ((hW e n ω).sub (hW δ n ω)) ⟨j, hj⟩
      simp only [E, dif_pos hj]
      generalize_proofs hA hB
      revert hA
      rw [← hadd]
      intro hA
      exact hh
    have hscale (ω : Ω) (n j : ℕ) (hn : 0 < n) (hj : j < n) :
        skewSpikeEigenvalue (X n ω) (hSkew n ω) false j = sigma * E e ω n j := by
      have hnoise (b c : Fin n) : skewSpikeNoise e n ω b c = sigma⁻¹ * skewSpikeNoise eps n ω b c := by
        by_cases hbc : b.val < c.val
        · simp [skewSpikeNoise, hbc, e]
        by_cases hcb : c.val < b.val
        · simp [skewSpikeNoise, hbc, hcb, e]
        simp [skewSpikeNoise, hbc, hcb]
      have hsig (b c : Fin n) : skewSpikeSignal a (u n) (v n) b c =
          sigma⁻¹ * skewSpikeSignal theta (u n) (v n) b c := by
        simp only [skewSpikeSignal, a, Finset.mul_sum, mul_assoc]
      have hmatrix : skewSpikeTimesI (X n ω) = (sigma : ℂ) • H e n ω := by
        ext b c
        change Complex.I * (X n ω b c : ℂ) = (sigma : ℂ) *
          (Complex.I * (((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise e n ω b c : ℝ) : ℂ) +
            Complex.I * (skewSpikeSignal a (u n) (v n) b c : ℂ))
        rw [hModel n hn ω b c, hnoise, hsig]
        push_cast
        have hne : (sigma : ℂ) ≠ 0 := by exact_mod_cast hSigma.ne'
        field_simp [hne]
        <;> ring
      let g (i : Fin (Fintype.card (Fin n))) := sigma * (hH e n ω).eigenvalues₀ i
      have hg : Antitone g := fun _ _ hij =>
        mul_le_mul_of_nonneg_left ((hH e n ω).eigenvalues₀_antitone hij) hSigma.le
      have hc : (skewSpikeTimesI (X n ω)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (g i : ℂ)) := by
        rw [hmatrix]
        let p : Fin n ≃ Fin (Fintype.card (Fin n)) :=
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
        refine (hchar (H e n ω) (hH e n ω) sigma).trans
          (Fintype.prod_equiv p _ _ (fun i => by unfold Matrix.IsHermitian.eigenvalues; rfl))
      have heq := hordered _ (skewSpikeTimesI_isHermitian _ (hSkew n ω)) g hg hc
      simpa only [skewSpikeEigenvalue, dif_pos hj, Bool.false_eq_true, if_false, E, g] using
        congrFun heq (Fin.cast (Fintype.card_fin n).symm ⟨j, hj⟩)
    let idx : Fin (2 * r) ≃ Fin (r + r) := (Fin.castOrderIso (Nat.two_mul r)).toEquiv
    let T : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
      Matrix.diagonal (fun i => (Fin.append a (fun j => -a j) (idx i) : ℝ))
    let plus (n : ℕ) (b : Fin n) (j : Fin r) : ℂ :=
      ((u n j b : ℂ) - Complex.I * (v n j b : ℂ)) / (Real.sqrt 2 : ℂ)
    let minus (n : ℕ) (b : Fin n) (j : Fin r) : ℂ :=
      ((u n j b : ℂ) + Complex.I * (v n j b : ℂ)) / (Real.sqrt 2 : ℂ)
    let U (n : ℕ) : Matrix (Fin n) (Fin (2 * r)) ℂ :=
      fun b i => Fin.append (plus n b) (minus n b) (idx i)
    have hd2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hd0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro hz
      rw [hz] at hd2
      norm_num at hd2
    have hU (n : ℕ) (hn : max 1 (2 * r) ≤ n) : (U n).conjTranspose * U n = 1 := by
      let f : Fin r × Bool → EuclideanSpace ℝ (Fin n) :=
        fun p => if p.2 then v n p.1 else u n p.1
      have horth (p q : Fin r × Bool) :
          (∑ b : Fin n, ((f p b : ℝ) : ℂ) * (f q b : ℂ)) = if p = q then 1 else 0 := by
        have h := (orthonormal_iff_ite.mp (hOrthonormal n (le_trans (le_max_right _ _) hn))) p q
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        have hh : (∑ b : Fin n, f p b * f q b) = if p = q then (1 : ℝ) else 0 := by
          simpa [dotProduct, mul_comm] using h
        have hcast : ((∑ b : Fin n, f p b * f q b : ℝ) : ℂ) =
            ∑ b : Fin n, ((f p b : ℝ) : ℂ) * (f q b : ℂ) := by push_cast; rfl
        rw [← hcast, hh]
        split_ifs <;> norm_num
      let sign (t : Bool) : ℂ := if t then 1 else -1
      let col (b : Fin n) (j : Fin r) (t : Bool) : ℂ :=
        ((u n j b : ℂ) + sign t * Complex.I * (v n j b : ℂ)) / (Real.sqrt 2 : ℂ)
      have hcol (j k : Fin r) (t s : Bool) :
          (∑ b : Fin n, star (col b j t) * col b k s) =
            if (j, t) = (k, s) then 1 else 0 := by
        have hprod (b : Fin n) : star (col b j t) * col b k s =
            ((u n j b : ℂ) * (u n k b : ℂ) +
              (sign s * Complex.I) * ((u n j b : ℂ) * (v n k b : ℂ)) -
              (sign t * Complex.I) * ((v n j b : ℂ) * (u n k b : ℂ)) +
              (sign t * sign s) * ((v n j b : ℂ) * (v n k b : ℂ))) * (2 : ℂ)⁻¹ := by
          have hsign : (starRingEnd ℂ) (sign t) = sign t := by cases t <;> simp [sign]
          simp only [col, Complex.star_def, map_div₀, map_add, map_mul, hsign,
            Complex.conj_I, Complex.conj_ofReal]
          field_simp [hd0]
          ring_nf
          rw [hd2, Complex.I_sq]
          ring
        simp only [hprod, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have h00 := horth (j, false) (k, false)
        have h01 := horth (j, false) (k, true)
        have h10 := horth (j, true) (k, false)
        have h11 := horth (j, true) (k, true)
        simp [f] at h00 h01 h10 h11
        rw [h00, h01, h10, h11]
        by_cases h : j = k
        · subst k
          cases t <;> cases s <;> norm_num [sign]
        · simp [h]
      ext i l
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hif : (if i = l then (1 : ℂ) else 0) = if idx i = idx l then 1 else 0 := by
        simp only [idx.injective.eq_iff]
      rw [hif]
      simp only [Matrix.conjTranspose_apply, U]
      generalize idx i = ii
      generalize idx l = ll
      revert ll
      refine Fin.addCases (fun j ll => ?_) (fun j ll => ?_) ii
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) ll
        · simpa [Fin.append_left, col, sign, plus, sub_eq_add_neg] using hcol j k false false
        · have hne : Fin.castAdd r j ≠ Fin.natAdd r k := by
            intro h
            have hv := congrArg Fin.val h
            change j.val = r + k.val at hv
            omega
          simp only [Fin.append_left, Fin.append_right, if_neg hne]
          simpa [col, sign, plus, minus, sub_eq_add_neg] using hcol j k false true
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) ll
        · have hne : Fin.natAdd r j ≠ Fin.castAdd r k := by
            intro h
            have hv := congrArg Fin.val h
            change r + j.val = k.val at hv
            omega
          simp only [Fin.append_left, Fin.append_right, if_neg hne]
          simpa [col, sign, plus, minus, sub_eq_add_neg] using hcol j k true false
        · simp only [Fin.append_right]
          simpa [col, sign, minus] using hcol j k true true
    have hfactor (n : ℕ) : U n * T * (U n).conjTranspose = S n := by
      ext b c
      rw [Matrix.mul_apply]
      change (∑ i : Fin (2*r), (U n * T) b i * (U n).conjTranspose i c) = _
      simp only [T, Matrix.mul_diagonal, Matrix.conjTranspose_apply, U]
      rw [Fintype.sum_equiv idx _ (fun i =>
        Fin.append (plus n b) (minus n b) i * (Fin.append a (fun j => -a j) i : ℝ) *
        star (Fin.append (plus n c) (minus n c) i)) (fun _ => rfl), Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, skewSpikeTimesI, S, skewSpikeSignal,
        Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [plus, minus, Complex.star_def, map_div₀, map_add, map_sub, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_sub]
      field_simp [hd0]
      ring_nf
      rw [hd2]
    have hrank (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
        Module.finrank ℂ (LinearMap.range (H δ n ω - W δ n ω).mulVecLin) ≤ 2 * r := by
      have hsub : H δ n ω - W δ n ω = S n := by dsimp [H]; abel
      rw [hsub, ← hfactor, Matrix.mul_assoc, Matrix.mulVecLin_mul]
      refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.finrank_range_le (U n).mulVecLin
    let m := (Finset.univ.filter fun j : Fin r => sigma < theta j).card
    let p0 : SkewSpikeNoiseIndex := ⟨(0, 1), by decide⟩
    let clip (L : ℤ) (x : ℝ) : ℝ := if |x| ≤ (L : ℝ) then x else 0
    let c (L : ℤ) : ℝ := ∫ ω, clip L (e p0 ω) ∂μ
    let s (L : ℤ) : ℝ := Real.sqrt (∫ ω, (clip L (e p0 ω) - c L) ^ (2 : ℕ) ∂μ)
    let tr (L : ℤ) (p : SkewSpikeNoiseIndex) (ω : Ω) : ℝ := (clip L (e p ω) - c L) / s L
    let τ (L : ℤ) : ℝ := Real.sqrt (∫ ω, (e p0 ω - tr L p0 ω) ^ (2 : ℕ) ∂μ)
    obtain ⟨L0, _, htr, hτ, hdiff⟩ :=
      variance_preserving_truncation_c85215bc μ e hmE hiE hdE hmeanE hvarE hfourE p0
    have hdiff' : ∀ᵐ ω ∂μ, ∀ L : ℤ, L0 ≤ L →
        Tendsto (fun n => ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W e n ω - W (tr L) n ω)‖)
          atTop (𝓝 (2 * τ L)) := by
      filter_upwards [hdiff] with ω hω
      intro L hL
      have h := hω L hL
      change Tendsto (fun n : ℕ => ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise e n ω) -
        ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise (tr L) n ω))‖)
        atTop (𝓝 (2 * τ L)) at h
      simpa only [hW'] using h
    have hcut : ∀ᵐ ω ∂μ, ∀ L : ℤ, L0 ≤ L →
        (∀ j : Fin r, j.val < m →
          Tendsto (fun n => E (tr L) ω n j.val) atTop (𝓝 (a j + 1 / a j))) ∧
        (∀ k : ℕ, Tendsto (fun n => E (tr L) ω n (m+k)) atTop (𝓝 (2 : ℝ))) := by
      apply ae_all_iff.mpr
      intro L
      by_cases hL : L0 ≤ L
      · have ht := htr L hL
        change 0 < s L ∧ (∀ p, Measurable (tr L p)) ∧ iIndepFun (tr L) μ ∧
          (∀ p q, IdentDistrib (tr L p) (tr L q) μ μ) ∧
          (∃ B : ℝ, ∀ p ω, |tr L p ω| ≤ B) ∧
          (∀ p, (∫ ω, tr L p ω ∂μ) = 0) ∧ (∀ p, variance (tr L p) μ = 1) at ht
        obtain ⟨_, htm, hti, htd, ⟨B, hB⟩, htmean, htvar⟩ := ht
        have htmom (p : SkewSpikeNoiseIndex) (k : ℕ) (_ : 0 < k) :
            Integrable (fun ω => |tr L p ω| ^ k) μ := by
          refine Integrable.of_bound ((htm p).abs.pow_const k).aestronglyMeasurable (B ^ k) ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          gcongr
          exact hB p ω
        let δ := tr L
        have hbg := normalized_spectral_background_c30344de μ δ htm hti htd htmean htvar htmom
          (H δ) (hH δ) ⟨2 * r, 1, le_rfl, fun n _ ω => by
            change Module.finrank ℂ (LinearMap.range (H δ n ω -
              ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise δ n ω)).mulVecLin) ≤ 2 * r
            rw [← hW']
            exact hrank δ n ω⟩
        have hc := compact_uniform_compression_05524823 μ δ htm hti htd htmean htvar htmom
          (2 * r) T U hU
        filter_upwards [hbg, hc] with ω hbgω hcω
        intro _
        have hnrm : Tendsto (fun n => ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W δ n ω)‖)
            atTop (𝓝 (2 : ℝ)) := by
          have hh := hbgω.1
          change Tendsto (fun n : ℕ => ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise δ n ω))‖)
            atTop (𝓝 (2 : ℝ)) at hh
          simpa only [hW'] using hh
        have hloc := secular_spectral_localization_78580d79 r a haOrder haPos
          (fun n => W δ n ω) U (fun n _ => hW δ n ω) hU hnrm
        dsimp only at hloc
        have heq (n : ℕ) : W δ n ω + U n * T * (U n).conjTranspose = H δ n ω := by
          rw [hfactor]
        have hta : T = Matrix.diagonal (fun i : Fin (2 * r) =>
            Complex.ofReal (Fin.append a (fun j : Fin r => -a j) (Fin.cast (Nat.two_mul r) i))) := rfl
        have htail (n : ℕ) (hn : max 1 (2*r) ≤ n) (q : Fin n) :
            ((hW δ n ω).add (show (U n * T * (U n).conjTranspose).IsHermitian by
              rw [hfactor]; exact hS n)).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm q) =
              (hH δ n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm q) := by
          generalize_proofs hp hq
          revert hp
          rw [heq]
          intro
          rfl
        have hloc' := hloc (fun f => by
          apply (hbgω.2 f).congr'
          filter_upwards [eventually_ge_atTop (max 1 (2*r))] with n hn
          congr 2
          apply Finset.sum_congr rfl
          intro j _
          simpa only [dif_pos hn, dif_pos j.isLt] using congrArg Measure.dirac (htail n hn j).symm)
          (fun K hK hKO => (hcω K hK hKO).2.2)
        constructor
        · intro j hj
          apply (hloc'.1 j (by simpa only [hm] using hj)).congr'
          filter_upwards [eventually_ge_atTop (max 1 (2*r)), eventually_gt_atTop j.val] with n hn hjn
          simpa only [dif_pos hn, E, dif_pos hjn] using htail n hn ⟨j.val, hjn⟩
        · intro k
          have h := hloc'.2 k
          rw [hm] at h
          apply h.congr'
          filter_upwards [eventually_ge_atTop (max 1 (2*r)), eventually_gt_atTop (m+k)] with n hn hkn
          have hkn' : (Finset.univ.filter fun j : Fin r => sigma < theta j).card + k < n := hkn
          simpa only [dif_pos hn, E, dif_pos hkn, dif_pos hkn'] using htail n hn ⟨m+k, hkn⟩
      · exact Filter.Eventually.of_forall (fun _ h => (hL h).elim)
    filter_upwards [hdiff', hcut] with ω hδ hω
    have htransfer (q : ℕ) (x : ℝ)
        (hq : ∀ L : ℤ, L0 ≤ L → Tendsto (fun n => E (tr L) ω n q) atTop (𝓝 x)) :
        Tendsto (fun n => skewSpikeEigenvalue (X n ω) (hSkew n ω) false q) atTop (𝓝 (sigma * x)) := by
      have he : Tendsto (fun n => E e ω n q) atTop (𝓝 x) := by
        refine Metric.tendsto_nhds.mpr (fun η hη => ?_)
        have hτ' := Metric.tendsto_nhds.mp (show Tendsto τ atTop (𝓝 0) from hτ) (η/8) (by positivity)
        obtain ⟨L, hL, hsmall⟩ := ((eventually_ge_atTop L0).and hτ').exists
        rw [Real.dist_eq, sub_zero] at hsmall
        have hnorm := Metric.tendsto_nhds.mp (hδ L hL) (η/4) (by positivity)
        have hclose := Metric.tendsto_nhds.mp (hq L hL) (η/2) (by positivity)
        filter_upwards [eventually_gt_atTop q, hnorm, hclose] with n hn hnormn hclosen
        simp only [Real.dist_eq] at hnormn hclosen ⊢
        have hu := le_abs_self (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W e n ω - W (tr L) n ω)‖ - 2 * τ L)
        have hv := le_abs_self (τ L)
        have hw := hweyl (tr L) ω n q hn
        have htriangle := abs_sub_le (E e ω n q) (E (tr L) ω n q) x
        linarith
      apply (he.const_mul sigma).congr'
      filter_upwards [eventually_gt_atTop q] with n hn
      exact (hscale ω n q (by omega) hn).symm
    constructor
    · intro j hj
      have h := htransfer j.val (a j + 1 / a j) (fun L hL => (hω L hL).1 j hj)
      have hloc : sigma * (a j + 1 / a j) = theta j + sigma ^ 2 / theta j := by
        dsimp [a]
        field_simp [hSigma.ne', (hPositive j).ne']
      rwa [hloc] at h
    · intro k
      simpa only [mul_comm sigma (2 : ℝ)] using
        htransfer (m + k) 2 (fun L hL => (hω L hL).2 k)
  filter_upwards [htop] with ω hω
  have hbottom (j : ℕ) (l : ℝ)
      (h : Tendsto (fun n => skewSpikeEigenvalue (X n ω) (hSkew n ω) false j) atTop (𝓝 l)) :
      Tendsto (fun n => skewSpikeEigenvalue (X n ω) (hSkew n ω) true j) atTop (𝓝 (-l)) := by
    apply h.neg.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (hreflect n j hn ω).symm
  exact ⟨hω.1, hω.2, fun j hj => hbottom j.val _ (hω.1 j hj),
    fun k => hbottom _ _ (hω.2 k)⟩
  /- @proof-region region.root.179db33de059 end -/

end Statlib.Imported

