import Lean
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Vocabulary
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Base

namespace PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false in
theorem resolvent_compression_uniform_estimate_a9610a3d : ∀ (r : ℕ) (N0 : ℕ)
    (K : Set ℂ) (hK_nonempty : K.Nonempty)
    (d : ℝ)
    (hd : d = sInf
      {t : ℝ | ∃ a : ℂ, a ∈ K ∧ ∃ x : ℝ, -2 ≤ x ∧ x ≤ 2 ∧
        t = dist a (x : ℂ)})
    (hd_pos : 0 < d)
    (W : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ)
    (hW_herm : ∀ n : ℕ, (W n).IsHermitian)
    (U : (n : ℕ) → Matrix (Fin n) (Fin (2 * r)) ℂ)
    (hU_ortho : ∀ n : ℕ, N0 ≤ n →
      Matrix.conjTranspose (U n) * U n = 1)
    (hW_spec : ∀ n : ℕ, N0 ≤ n → ∀ i : Fin n,
      (hW_herm n).eigenvalues i ∈
        Set.Icc ((-2 : ℝ) - d / 4) ((2 : ℝ) + d / 4)),
    ∀ n : ℕ, N0 ≤ n →
      (∀ a : ℂ, a ∈ K →
        IsUnit (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))) ∧
      (∀ a : ℂ, a ∈ K →
        ‖Matrix.conjTranspose (U n) *
            (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * U n‖ ≤
          (2 : ℝ) / d) ∧
      (∀ a : ℂ, a ∈ K → ∀ b : ℂ, b ∈ K →
        ‖Matrix.conjTranspose (U n) *
              (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * U n -
            Matrix.conjTranspose (U n) *
              (W n - b • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * U n‖ ≤
          (4 : ℝ) / d ^ 2 * ‖a - b‖) := by
  /- @proof-region region.target-node.session.3c22187188b01005 begin -/
  intro r N0 K hK_nonempty d hd hd_pos W hW_herm U hU_ortho hW_spec
  intro n hn
  have hS_bdd : BddBelow
      {t : ℝ | ∃ a : ℂ, a ∈ K ∧ ∃ x : ℝ, -2 ≤ x ∧ x ≤ 2 ∧
        t = dist a (x : ℂ)} := by
    refine ⟨0, ?_⟩
    rintro t ⟨a, _ha, x, _hx1, _hx2, rfl⟩
    exact dist_nonneg
  have hdist_ge : ∀ a : ℂ, a ∈ K → ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      d ≤ dist a (x : ℂ) := by
    intro a ha x hx1 hx2
    rw [hd]
    exact csInf_le hS_bdd ⟨a, ha, x, hx1, hx2, rfl⟩
  have heig_dist : ∀ a : ℂ, a ∈ K → ∀ i : Fin n,
      (3 : ℝ) * d / 4 ≤ ‖a - (((hW_herm n).eigenvalues i : ℝ) : ℂ)‖ := by
    intro a ha i
    set lam : ℝ := (hW_herm n).eigenvalues i with hlam_def
    have hlam : -2 - d / 4 ≤ lam ∧ lam ≤ 2 + d / 4 := hW_spec n hn i
    have hlamx : ∃ x : ℝ, -2 ≤ x ∧ x ≤ 2 ∧ |lam - x| ≤ d / 4 := by
      by_cases hlt : lam < -2
      · refine ⟨-2, by norm_num, by norm_num, ?_⟩
        have hneg : lam - (-2 : ℝ) < 0 := by linarith
        rw [abs_of_neg hneg]
        linarith [hlam.1]
      · push_neg at hlt
        by_cases hgt : 2 < lam
        · refine ⟨2, by norm_num, by norm_num, ?_⟩
          have hpos : 0 ≤ lam - 2 := by linarith
          rw [abs_of_nonneg hpos]
          linarith [hlam.2]
        · push_neg at hgt
          refine ⟨lam, hlt, hgt, ?_⟩
          rw [sub_self, abs_zero]
          linarith [hd_pos]
    obtain ⟨x, hx1, hx2, hxabs⟩ := hlamx
    have hxdist : d ≤ ‖a - (x : ℂ)‖ := by
      have h := hdist_ge a ha x hx1 hx2
      simpa [dist_eq_norm] using h
    have hlamxnorm : ‖(lam : ℂ) - (x : ℂ)‖ ≤ d / 4 := by
      have hcast : (lam : ℂ) - (x : ℂ) = ((lam - x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact hxabs
    have htri : ‖a - (x : ℂ)‖ - ‖(lam : ℂ) - (x : ℂ)‖ ≤
        ‖a - (lam : ℂ)‖ := by
      have h := norm_sub_norm_le (a - (x : ℂ)) ((lam : ℂ) - (x : ℂ))
      have hdiff : (a - (x : ℂ)) - ((lam : ℂ) - (x : ℂ)) = a - (lam : ℂ) := by
        ring
      simpa [hdiff] using h
    linarith
  let eig : Matrix (Fin n) (Fin n) ℂ := ↑(hW_herm n).eigenvectorUnitary
  let diagEig : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (((hW_herm n).eigenvalues i : ℝ) : ℂ))
  have heig_star_mul : star eig * eig = 1 := by
    simpa [eig] using
      (Matrix.UnitaryGroup.star_mul_self (hW_herm n).eigenvectorUnitary)
  have heig_mul_star : eig * star eig = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp
      (hW_herm n).eigenvectorUnitary.property
    simpa [eig] using h
  have hdiag_decomp : star eig * W n * eig = diagEig := by
    have h := (hW_herm n).conjStarAlgAut_star_eigenvectorUnitary
    simpa [eig, diagEig, Unitary.conjStarAlgAut_apply] using h
  have hW_eq : W n = eig * diagEig * star eig := by
    calc
      W n = (eig * star eig) * W n * (eig * star eig) := by
        rw [heig_mul_star]
        simp
      _ = eig * (star eig * W n * eig) * star eig := by
        simp only [Matrix.mul_assoc]
      _ = eig * diagEig * star eig := by
        rw [hdiag_decomp]
  have hone_norm_le : ∀ m : ℕ,
      ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
    intro m
    by_cases hm : Nonempty (Fin m)
    · haveI := hm
      simp
    · haveI : IsEmpty (Fin m) := ⟨fun x => hm ⟨x⟩⟩
      have hzero : (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        ext i
        exact isEmptyElim i
      rw [hzero, norm_zero]
      norm_num
  have heig_norm_le : ‖eig‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self eig
    have hstar : eig.conjTranspose * eig = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using heig_star_mul
    rw [hstar] at h
    have h1 := hone_norm_le n
    have hnn := norm_nonneg eig
    nlinarith
  have heig_star_norm_le : ‖star eig‖ ≤ 1 := by
    have h : ‖eig.conjTranspose‖ = ‖eig‖ := Matrix.l2_opNorm_conjTranspose eig
    have hstar : star eig = eig.conjTranspose := Matrix.star_eq_conjTranspose eig
    rw [hstar, h]
    exact heig_norm_le
  have hres : ∀ a : ℂ, a ∈ K →
      IsUnit (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
        eig * Matrix.diagonal
          (fun i => ((((hW_herm n).eigenvalues i : ℝ) : ℂ) - a)⁻¹) * star eig ∧
      ‖(W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹‖ ≤ (2 : ℝ) / d ∧
      (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = 1 ∧
      (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
          (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    intro a ha
    let A : Matrix (Fin n) (Fin n) ℂ := W n - a • (1 : Matrix (Fin n) (Fin n) ℂ)
    let v : Fin n → ℂ := fun i => (((hW_herm n).eigenvalues i : ℝ) : ℂ) - a
    let w : Fin n → ℂ := fun i => (v i)⁻¹
    let diagV : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal v
    let diagW : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal w
    have hdiagEig_sub : diagEig - a • (1 : Matrix (Fin n) (Fin n) ℂ) = diagV := by
      ext i j
      by_cases hij : i = j
      · rcases hij with rfl
        simp [diagEig, diagV, v, Matrix.diagonal_apply]
      · simp [diagEig, diagV, v, Matrix.diagonal_apply, hij]
    have hscalar_conj : eig * (a • (1 : Matrix (Fin n) (Fin n) ℂ)) * star eig =
        a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      calc
        eig * (a • (1 : Matrix (Fin n) (Fin n) ℂ)) * star eig =
            (a • (eig * (1 : Matrix (Fin n) (Fin n) ℂ))) * star eig := by
              rw [Matrix.mul_smul]
        _ = a • (eig * (1 : Matrix (Fin n) (Fin n) ℂ) * star eig) := by
              rw [Matrix.smul_mul]
        _ = a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
              simp [heig_mul_star]
    have hA_eq : A = eig * diagV * star eig := by
      change W n - a • (1 : Matrix (Fin n) (Fin n) ℂ) = eig * diagV * star eig
      calc
        W n - a • (1 : Matrix (Fin n) (Fin n) ℂ) =
            eig * diagEig * star eig - a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
              rw [hW_eq]
        _ = eig * diagEig * star eig -
              eig * (a • (1 : Matrix (Fin n) (Fin n) ℂ)) * star eig := by
              rw [hscalar_conj]
        _ = eig * (diagEig - a • (1 : Matrix (Fin n) (Fin n) ℂ)) * star eig := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = eig * diagV * star eig := by
              rw [hdiagEig_sub]
    have hv_ne : ∀ i, v i ≠ 0 := by
      intro i
      have hpos : 0 < ‖v i‖ := by
        dsimp [v]
        rw [norm_sub_rev]
        linarith [heig_dist a ha i, hd_pos]
      exact norm_ne_zero_iff.mp (ne_of_gt hpos)
    have hw_bound : ∀ i, ‖w i‖ ≤ (2 : ℝ) / d := by
      intro i
      have hvnorm : (3 : ℝ) * d / 4 ≤ ‖v i‖ := by
        dsimp [v]
        rw [norm_sub_rev]
        exact heig_dist a ha i
      have hwval : ‖w i‖ = (‖v i‖)⁻¹ := by
        simp [w, norm_inv]
      rw [hwval]
      have hinvle : (‖v i‖)⁻¹ ≤ ((3 : ℝ) * d / 4)⁻¹ := by
        exact inv_anti₀ (by linarith [hd_pos]) hvnorm
      have hconst : ((3 : ℝ) * d / 4)⁻¹ = (4 : ℝ) / (3 * d) := by
        field_simp
      have hfinal : (4 : ℝ) / (3 * d) ≤ (2 : ℝ) / d := by
        field_simp [ne_of_gt hd_pos]
        nlinarith
      linarith
    have hdiag_vw : diagV * diagW = 1 := by
      ext i j
      by_cases hij : i = j
      · rcases hij with rfl
        simp [diagV, diagW, w, hv_ne i]
      · simp [diagV, diagW, hij]
    have hdiag_wv : diagW * diagV = 1 := by
      ext i j
      by_cases hij : i = j
      · rcases hij with rfl
        simp [diagV, diagW, w, hv_ne i]
      · simp [diagV, diagW, hij]
    have hAB : A * (eig * diagW * star eig) = 1 := by
      change A * (eig * diagW * star eig) = 1
      rw [hA_eq]
      calc
        (eig * diagV * star eig) * (eig * diagW * star eig) =
            eig * diagV * (star eig * eig) * diagW * star eig := by
              simp only [Matrix.mul_assoc]
        _ = eig * diagV * diagW * star eig := by
              rw [heig_star_mul]
              simp
        _ = eig * (diagV * diagW) * star eig := by
              simp only [Matrix.mul_assoc]
        _ = eig * 1 * star eig := by
              rw [hdiag_vw]
        _ = 1 := by
              simp [heig_mul_star]
    have hBA : (eig * diagW * star eig) * A = 1 := by
      rw [hA_eq]
      calc
        (eig * diagW * star eig) * (eig * diagV * star eig) =
            eig * diagW * (star eig * eig) * diagV * star eig := by
              simp only [Matrix.mul_assoc]
        _ = eig * diagW * diagV * star eig := by
              rw [heig_star_mul]
              simp
        _ = eig * (diagW * diagV) * star eig := by
              simp only [Matrix.mul_assoc]
        _ = eig * 1 * star eig := by
              rw [hdiag_wv]
        _ = 1 := by
              simp [heig_mul_star]
    have hunit : IsUnit A :=
      ⟨⟨A, eig * diagW * star eig, hAB, hBA⟩, rfl⟩
    have hinv_eq_A : A⁻¹ = eig * diagW * star eig :=
      Matrix.inv_eq_right_inv hAB
    have hA_mul_inv : A * A⁻¹ = 1 := by
      rw [hinv_eq_A]
      exact hAB
    have h_inv_mul_A : A⁻¹ * A = 1 := by
      rw [hinv_eq_A]
      exact hBA
    have h2d : 0 ≤ (2 : ℝ) / d :=
      div_nonneg (by norm_num) (le_of_lt hd_pos)
    have hdiag_norm_le : ‖diagW‖ ≤ (2 : ℝ) / d := by
      change ‖Matrix.diagonal w‖ ≤ (2 : ℝ) / d
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg h2d).2 hw_bound
    have hB_norm : ‖eig * diagW * star eig‖ ≤ (2 : ℝ) / d := by
      calc
        ‖eig * diagW * star eig‖ ≤ ‖eig * diagW‖ * ‖star eig‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ (‖eig‖ * ‖diagW‖) * ‖star eig‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul eig diagW) (norm_nonneg _)
        _ ≤ (1 * ((2 : ℝ) / d)) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul heig_norm_le hdiag_norm_le (norm_nonneg _) (by norm_num)
          · exact heig_star_norm_le
          · exact norm_nonneg _
          · exact mul_nonneg (by norm_num) h2d
        _ = (2 : ℝ) / d := by
          ring
    have hinv_norm_A : ‖A⁻¹‖ ≤ (2 : ℝ) / d := by
      rw [hinv_eq_A]
      exact hB_norm
    exact ⟨hunit, hinv_eq_A, hinv_norm_A, hA_mul_inv, h_inv_mul_A⟩
  have hU_norm_le : ‖U n‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (U n)
    rw [hU_ortho n hn] at h
    have h1 := hone_norm_le (2 * r)
    have hnn := norm_nonneg (U n)
    nlinarith
  have hUstar_norm_le : ‖Matrix.conjTranspose (U n)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU_norm_le
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact (hres a ha).1
  · intro a ha
    obtain ⟨_, _, hGnorm, _, _⟩ := hres a ha
    have h2d : 0 ≤ (2 : ℝ) / d :=
      div_nonneg (by norm_num) (le_of_lt hd_pos)
    calc
      ‖Matrix.conjTranspose (U n) *
            (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * U n‖ ≤
          ‖Matrix.conjTranspose (U n) *
            (W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹‖ * ‖U n‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Matrix.conjTranspose (U n)‖ *
            ‖(W n - a • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹‖) * ‖U n‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ((2 : ℝ) / d)) * 1 := by
        apply mul_le_mul
        · exact mul_le_mul hUstar_norm_le hGnorm (norm_nonneg _) (by norm_num)
        · exact hU_norm_le
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) h2d
      _ = (2 : ℝ) / d := by
        ring
  · intro a ha b hb
    let A : Matrix (Fin n) (Fin n) ℂ :=
      W n - a • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Bm : Matrix (Fin n) (Fin n) ℂ :=
      W n - b • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Ga : Matrix (Fin n) (Fin n) ℂ := A⁻¹
    let Gb : Matrix (Fin n) (Fin n) ℂ := Bm⁻¹
    obtain ⟨_, _, hGanorm, _, hAinvMul⟩ := hres a ha
    obtain ⟨_, _, hGbnorm, hBmul, _⟩ := hres b hb
    have hBmA : Bm - A = (a - b) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      dsimp [A, Bm]
      rw [sub_sub_sub_cancel_left, ← sub_smul]
    have hGdiff : Ga - Gb = (a - b) • (Ga * Gb) := by
      have h1 : Ga * (1 : Matrix (Fin n) (Fin n) ℂ) =
          Ga * (Bm * Gb) := by
        rw [hBmul]
      have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) * Gb =
          (Ga * A) * Gb := by
        rw [hAinvMul]
      have hstep2 : Ga * (Bm * Gb) - (Ga * A) * Gb =
          Ga * (Bm - A) * Gb := by
        calc
          Ga * (Bm * Gb) - (Ga * A) * Gb =
              (Ga * Bm) * Gb - (Ga * A) * Gb := by
                conv_rhs => rw [Matrix.mul_assoc]
          _ = (Ga * Bm - Ga * A) * Gb := by
                conv_rhs => rw [Matrix.sub_mul]
          _ = Ga * (Bm - A) * Gb := by
                conv_rhs => rw [Matrix.mul_sub]
      calc
        Ga - Gb = Ga * (1 : Matrix (Fin n) (Fin n) ℂ) -
            (1 : Matrix (Fin n) (Fin n) ℂ) * Gb := by
              simp
        _ = Ga * (Bm * Gb) - (Ga * A) * Gb := by
              rw [h1, h2]
        _ = Ga * (Bm - A) * Gb := hstep2
        _ = Ga * ((a - b) • (1 : Matrix (Fin n) (Fin n) ℂ)) * Gb := by
              rw [hBmA]
        _ = (a - b) • (Ga * Gb) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
              simp
    have hGdiff_norm : ‖Ga - Gb‖ ≤
        (4 : ℝ) / d ^ 2 * ‖a - b‖ := by
      rw [hGdiff, norm_smul]
      have hprod : ‖Ga‖ * ‖Gb‖ ≤ ((2 : ℝ) / d) * ((2 : ℝ) / d) := by
        have h2d : 0 ≤ (2 : ℝ) / d :=
          div_nonneg (by norm_num) (le_of_lt hd_pos)
        exact mul_le_mul hGanorm hGbnorm (norm_nonneg _) h2d
      calc
        ‖a - b‖ * ‖Ga * Gb‖ ≤ ‖a - b‖ * (‖Ga‖ * ‖Gb‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul Ga Gb) (norm_nonneg _)
        _ ≤ ‖a - b‖ * (((2 : ℝ) / d) * ((2 : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = (4 : ℝ) / d ^ 2 * ‖a - b‖ := by
          field_simp [ne_of_gt hd_pos]
          ring
    have hMdiff :
        Matrix.conjTranspose (U n) * Ga * U n -
            Matrix.conjTranspose (U n) * Gb * U n =
          Matrix.conjTranspose (U n) * (Ga - Gb) * U n := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    change ‖Matrix.conjTranspose (U n) * Ga * U n -
        Matrix.conjTranspose (U n) * Gb * U n‖ ≤
      (4 : ℝ) / d ^ 2 * ‖a - b‖
    rw [hMdiff]
    have hbound_nonneg : 0 ≤ (4 : ℝ) / d ^ 2 * ‖a - b‖ := by
      exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg d)) (norm_nonneg _)
    calc
      ‖Matrix.conjTranspose (U n) * (Ga - Gb) * U n‖ ≤
          ‖Matrix.conjTranspose (U n) * (Ga - Gb)‖ * ‖U n‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Matrix.conjTranspose (U n)‖ * ‖Ga - Gb‖) * ‖U n‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ((4 : ℝ) / d ^ 2 * ‖a - b‖)) * 1 := by
        apply mul_le_mul
        · exact mul_le_mul hUstar_norm_le hGdiff_norm (norm_nonneg _) (by norm_num)
        · exact hU_norm_le
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) hbound_nonneg
      _ = (4 : ℝ) / d ^ 2 * ‖a - b‖ := by
        ring
  /- @proof-region region.target-node.session.3c22187188b01005 end -/

end Statlib.Imported

