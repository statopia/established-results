import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.ProvedNodes
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_2
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (Y D : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin L) ℝ)
    (alphaStar : Fin L → ℝ) (betaStar : ℝ) (eps : Fin n → ℝ)
    (s : ℕ) (hs_card : s = supportCard alphaStar)
    (h_model : Y = Z.mulVec alphaStar + betaStar • D + eps)
    (hY_center : ∑ i : Fin n, Y i = 0)
    (hD_center : ∑ i : Fin n, D i = 0)
    (hZ_center : ∀ j : Fin L, ∑ i : Fin n, Z i j = 0)
    (hZ_unit : ∀ j : Fin L,
      Statlib.HighDim.Vocabulary.l2NormSq (fun i : Fin n => Z i j) = 1)
    (hZ_gram : (Z.transpose * Z).det ≠ 0)
    (hD_pos : 0 < ∑ i : Fin n, D i ^ 2)
    (hatD : Fin n → ℝ) (h_hatD : hatD = (orthProj Z).mulVec D)
    (h_hatD_pos : 0 < Statlib.HighDim.Vocabulary.l2NormSq hatD)
    (hRIP : 2 * ripLower Z (2 * s) >
      ripUpper Z (2 * s) + 2 * ripUpper (projVec hatD * Z) (2 * s))
    (lam : ℝ) (hlam_pos : 0 < lam)
    (hlam : 3 * ‖(Z.transpose * (1 - projVec hatD)).mulVec eps‖ ≤ lam)
    (alphaHat : Fin L → ℝ) (betaHat : ℝ)
    (h_min : ∀ theta : (Fin L → ℝ) × ℝ,
      sisViveObjective Z Y D lam (alphaHat, betaHat) ≤
        sisViveObjective Z Y D lam theta) :
    |betaHat - betaStar| ≤
      |∑ i : Fin n, hatD i * eps i| /
          Statlib.HighDim.Vocabulary.l2NormSq hatD
      + (1 / Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hatD)) *
          ((((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
              Real.sqrt
                ((s : ℝ) * ripUpper (projVec hatD * Z) (2 * s))) /
            (2 * ripLower Z (2 * s) - ripUpper Z (2 * s) -
              2 * ripUpper (projVec hatD * Z) (2 * s))))
:= by
  /- @proof-region region.root.5303500a2a97 begin -/
  classical
  let PZ : Matrix (Fin n) (Fin n) ℝ := orthProj Z
  let Phat : Matrix (Fin n) (Fin n) ℝ := projVec hatD
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - Phat
  let A : Matrix (Fin n) (Fin L) ℝ := Q * Z
  let e : Fin n → ℝ := Q.mulVec (PZ.mulVec eps)
  let b0 : Fin n → ℝ := Q.mulVec (PZ.mulVec Y)
  have hs_le : s ≤ L := by
    rw [hs_card]
    simpa [supportCard] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin L)))
        (p := fun j => alphaStar j ≠ 0))
  have hs_pos : 1 ≤ s := by
    by_contra hnot
    have hs0 : s = 0 := by omega
    have hempty : ∀ M : Matrix (Fin n) (Fin L) ℝ, ripSet M 0 = ∅ := by
      intro M
      ext r
      simp only [ripSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, ha0, hsp, rfl⟩
      apply ha0
      funext j
      have hcard : (Finset.univ.filter (fun k : Fin L => a k ≠ 0)).card = 0 := by
        simpa [supportCard] using hsp
      have hfilter := Finset.card_eq_zero.mp hcard
      have hjnot : j ∉ Finset.univ.filter (fun k : Fin L => a k ≠ 0) := by
        rw [hfilter]
        simp
      simpa using hjnot
    have hupper0 : ∀ M : Matrix (Fin n) (Fin L) ℝ, ripUpper M 0 = 0 := by
      intro M
      simp [ripUpper, hempty M]
    have hlower0 : ∀ M : Matrix (Fin n) (Fin L) ℝ, ripLower M 0 = 0 := by
      intro M
      simp [ripLower, hempty M]
    rw [hs0] at hRIP
    rw [hlower0 Z, hupper0 Z, hupper0 (projVec hatD * Z)] at hRIP
    norm_num at hRIP
  have hhatD_ne : hatD ≠ 0 := by
    intro h0
    have hz : Statlib.HighDim.Vocabulary.l2NormSq hatD = 0 := by
      simp [h0, Statlib.HighDim.Vocabulary.l2NormSq]
    linarith
  let G : Matrix (Fin L) (Fin L) ℝ := Z.transpose * Z
  have hGunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hZ_gram
  have hGsymm : G.transpose = G := by
    simp [G, Matrix.transpose_mul]
  have hG_inv_symm : G⁻¹.transpose = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGsymm]
  have hG_mul_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGunit
  have hG_inv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGunit
  have hPZ_symm : PZ.transpose = PZ := by
    simp [PZ, orthProj, G, Matrix.transpose_mul, hG_inv_symm, Matrix.mul_assoc]
  have hPZ_idem : PZ * PZ = PZ := by
    calc
      PZ * PZ = Z * (G⁻¹ * (G * (G⁻¹ * Z.transpose))) := by
        simp only [PZ, orthProj, G, Matrix.mul_assoc]
      _ = Z * (G⁻¹ * ((G * G⁻¹) * Z.transpose)) := by
        rw [← Matrix.mul_assoc G G⁻¹ Z.transpose]
      _ = PZ := by
        simp [PZ, orthProj, G, Matrix.mul_assoc, hG_mul_inv]
  have hPZ_mul_Z : PZ * Z = Z := by
    calc
      PZ * Z = Z * (G⁻¹ * G) := by
        simp [PZ, orthProj, G, Matrix.mul_assoc]
      _ = Z := by simp [hG_inv_mul]
  let sD : ℝ := Statlib.HighDim.Vocabulary.l2NormSq hatD
  have hsD_pos : 0 < sD := h_hatD_pos
  have hproj_mulVec : ∀ x : Fin n → ℝ,
      Phat.mulVec x = ((∑ j : Fin n, hatD j * x j) / sD) • hatD := by
    intro x
    let M : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => hatD i)
    let N : Matrix (Fin 1) (Fin 1) ℝ := M.transpose * M
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => sD⁻¹)
    have hNmulB : N * B = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      have hN00 : N 0 0 = sD := by
        simp [N, M, sD, Matrix.mul_apply, Matrix.transpose_apply,
          Statlib.HighDim.Vocabulary.l2NormSq, sq]
      simp [B, Matrix.mul_apply, Fin.sum_univ_one, hN00, hsD_pos.ne']
    have hNinv : N⁻¹ = B := Matrix.inv_eq_right_inv hNmulB
    have hPmat : Phat = M * B * M.transpose := by
      change projVec hatD = M * B * M.transpose
      change M * N⁻¹ * M.transpose = M * B * M.transpose
      rw [hNinv]
    rw [hPmat]
    ext i
    simp only [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin n, (M * B * M.transpose) i j * x j
          = ∑ j : Fin n, (hatD i * sD⁻¹) * (hatD j * x j) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [M, B, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_one]
              ring
      _ = (hatD i * sD⁻¹) * ∑ j : Fin n, hatD j * x j := by
              rw [Finset.mul_sum]
      _ = ((∑ j : Fin n, hatD j * x j) / sD) * hatD i := by
              rw [div_eq_mul_inv]
              ring
  have hdot_self : (∑ j : Fin n, hatD j * hatD j) = sD := by
    simp [sD, Statlib.HighDim.Vocabulary.l2NormSq, sq]
  have hPhat_mulVec_hatD : Phat.mulVec hatD = hatD := by
    rw [hproj_mulVec]
    have hc : (∑ j : Fin n, hatD j * hatD j) / sD = 1 := by
      rw [hdot_self]
      exact div_self hsD_pos.ne'
    simp [hc]
  have hPhat_entry : ∀ i j : Fin n, Phat i j = hatD i * hatD j / sD := by
    intro i j
    let ej : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hleft : Phat.mulVec ej i = Phat i j := by
      simp [Matrix.mulVec, dotProduct, ej]
    have hsum : (∑ k : Fin n, hatD k * ej k) = hatD j := by
      simp [ej]
    have h := congr_fun (hproj_mulVec ej) i
    rw [hleft, hsum] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hPhat_symm : Phat.transpose = Phat := by
    ext i j
    rw [Matrix.transpose_apply, hPhat_entry, hPhat_entry]
    ring
  have hPhat_idem : Phat * Phat = Phat := by
    ext i j
    let ej : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hleft : (Phat * Phat).mulVec ej i = (Phat * Phat) i j := by
      simp [Matrix.mulVec, dotProduct, ej]
    have hcomp : (Phat * Phat).mulVec ej = Phat.mulVec (Phat.mulVec ej) :=
      (Matrix.mulVec_mulVec ej Phat Phat).symm
    have hstep : Phat.mulVec (Phat.mulVec ej) = Phat.mulVec ej := by
      rw [hproj_mulVec ej, Matrix.mulVec_smul, hPhat_mulVec_hatD]
    calc
      (Phat * Phat) i j = (Phat * Phat).mulVec ej i := hleft.symm
      _ = Phat.mulVec (Phat.mulVec ej) i := by rw [hcomp]
      _ = Phat.mulVec ej i := by rw [hstep]
      _ = Phat i j := by simp [Matrix.mulVec, dotProduct, ej]
  have hQ_symm : Q.transpose = Q := by
    simp [Q, Matrix.transpose_sub, hPhat_symm]
  have hQ_idem : Q * Q = Q := by
    rw [show Q * Q = (1 - Phat) * (1 - Phat) from rfl]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hPhat_idem]
    simp [Q]
  have hb0_def : b0 = Q.mulVec (PZ.mulVec Y) := rfl
  have he_def : e = Q.mulVec (PZ.mulVec eps) := rfl
  have hQ_hatD : Q.mulVec hatD = 0 := by
    simp [Q, Matrix.sub_mulVec, Matrix.one_mulVec, hPhat_mulVec_hatD]
  have h_lasso_min : ∀ alpha : Fin L → ℝ,
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (b0 - A.mulVec alphaHat) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (b0 - A.mulVec alpha) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alpha := by
    exact sisvive_profiling_reduction_1f1baf24 n L hn hL Y D Z lam hlam_pos
      PZ hPZ_symm hPZ_idem hPZ_mul_Z hatD h_hatD hhatD_ne Q rfl A rfl
      b0 rfl alphaHat betaHat (by
        intro theta
        simpa only [sisViveObjective, PZ] using h_min theta)
  have hb0_model : b0 = A.mulVec alphaStar + e := by
    have hPD : PZ.mulVec D = hatD := by
      simpa [PZ, orthProj] using h_hatD.symm
    have hPY : PZ.mulVec Y =
        Z.mulVec alphaStar + betaStar • hatD + PZ.mulVec eps := by
      rw [h_model]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hPZ_mul_Z, hPD]
    calc
      b0 = Q.mulVec (PZ.mulVec Y) := rfl
      _ = Q.mulVec (Z.mulVec alphaStar + betaStar • hatD + PZ.mulVec eps) := by
            rw [hPY]
      _ = Q.mulVec (Z.mulVec alphaStar) +
            Q.mulVec (betaStar • hatD) + Q.mulVec (PZ.mulVec eps) := by
            simp [Matrix.mulVec_add]
      _ = A.mulVec alphaStar + e := by
            simp [Matrix.mulVec_smul, Matrix.mulVec_mulVec, A, e, hQ_hatD]
  have hPZ_hatD : PZ.mulVec hatD = hatD := by
    have hh : hatD = PZ.mulVec D := by
      simpa [PZ, orthProj] using h_hatD
    rw [hh]
    rw [Matrix.mulVec_mulVec D PZ PZ, hPZ_idem]
  have hPZ_Phat : PZ * Phat = Phat := by
    ext i j
    calc
      (PZ * Phat) i j = ∑ k : Fin n, PZ i k * (hatD k * hatD j / sD) := by
        simp [Matrix.mul_apply, hPhat_entry]
      _ = (hatD j / sD) * (∑ k : Fin n, PZ i k * hatD k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = (hatD j / sD) * hatD i := by
        congr 1
        simpa [Matrix.mulVec, dotProduct] using congr_fun hPZ_hatD i
      _ = Phat i j := by
        rw [hPhat_entry]
        ring
  have hPZ_QZ : PZ * (Q * Z) = Q * Z := by
    calc
      PZ * (Q * Z) = (PZ * Q) * Z := (Matrix.mul_assoc PZ Q Z).symm
      _ = (PZ * (1 - Phat)) * Z := rfl
      _ = (PZ - Phat) * Z := by
        rw [Matrix.mul_sub, Matrix.mul_one, hPZ_Phat]
      _ = PZ * Z - Phat * Z := by rw [Matrix.sub_mul]
      _ = Z - Phat * Z := by rw [hPZ_mul_Z]
      _ = (1 - Phat) * Z := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Q * Z := rfl
  have hzero1 : (1 - PZ) * A = 0 := by
    change (1 - PZ) * (Q * Z) = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hPZ_QZ, sub_self]
  have hzeroT : A.transpose * (1 - PZ) = 0 := by
    have htr := congrArg Matrix.transpose hzero1
    simpa [Matrix.transpose_mul, hPZ_symm] using htr
  have hA_T : A.transpose = Z.transpose * Q := by
    simp [A, Matrix.transpose_mul, hQ_symm]
  have hkill : (Z.transpose * Q) * (1 - PZ) = 0 := by
    rw [← hA_T]
    exact hzeroT
  have hvec_eq : (A.transpose).mulVec e = (Z.transpose * Q).mulVec eps := by
    rw [hA_T]
    calc
      (Z.transpose * Q).mulVec (Q.mulVec (PZ.mulVec eps))
          = ((Z.transpose * Q) * Q).mulVec (PZ.mulVec eps) :=
              Matrix.mulVec_mulVec (PZ.mulVec eps) (Z.transpose * Q) Q
      _ = (Z.transpose * Q).mulVec (PZ.mulVec eps) := by
            have hm : (Z.transpose * Q) * Q = Z.transpose * Q := by
              rw [Matrix.mul_assoc, hQ_idem]
            rw [hm]
      _ = (Z.transpose * Q).mulVec eps := by
            have hdiff : (Z.transpose * Q).mulVec eps -
                (Z.transpose * Q).mulVec (PZ.mulVec eps) = 0 := by
              rw [← Matrix.mulVec_sub]
              have heps : eps - PZ.mulVec eps = (1 - PZ).mulVec eps := by
                simp [Matrix.sub_mulVec, Matrix.one_mulVec]
              rw [heps]
              rw [Matrix.mulVec_mulVec eps (Z.transpose * Q) (1 - PZ)]
              rw [hkill]
              simp
            exact (sub_eq_zero.mp hdiff).symm
  have h_noise : 3 * ‖(A.transpose).mulVec e‖ ≤ lam := by
    rw [hvec_eq]
    simpa [Q, Phat] using hlam
  have hA_transfer : ripUpper A (2 * s) ≤ ripUpper Z (2 * s) ∧
      ripLower A (2 * s) ≥
        ripLower Z (2 * s) - ripUpper (Phat * Z) (2 * s) := by
    simpa [A, Q] using
      projected_design_rip_transfer_ac00201d n L (2 * s) hn hL (by omega)
        Z Phat hPhat_symm hPhat_idem
  have hD0_pos : 0 < 2 * ripLower Z (2 * s) - ripUpper Z (2 * s) -
      2 * ripUpper (Phat * Z) (2 * s) := by
    have hRIP' : 2 * ripLower Z (2 * s) >
        ripUpper Z (2 * s) + 2 * ripUpper (Phat * Z) (2 * s) := by
      simpa [Phat] using hRIP
    linarith
  have hRIP_A : (3 + 1 : ℝ) * ripUpper A (2 * s) <
      (3 * 3 - 1 : ℝ) * ripLower A (2 * s) := by
    have hDA_pos : 0 < 2 * ripLower A (2 * s) - ripUpper A (2 * s) := by
      linarith [hA_transfer.1, hA_transfer.2, hD0_pos]
    linarith
  let h : Fin L → ℝ := alphaHat - alphaStar
  have dot_adj_mat : ∀ {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
      (u : Fin m → ℝ) (v : Fin r → ℝ),
      (∑ i : Fin m, u i * M.mulVec v i) =
        ∑ j : Fin r, v j * ((M.transpose).mulVec u j) := by
    intro m r M u v
    calc
      (∑ i : Fin m, u i * M.mulVec v i)
          = ∑ i : Fin m, ∑ j : Fin r, u i * (M i j * v j) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.mul_sum]
      _ = ∑ j : Fin r, ∑ i : Fin m, u i * (M i j * v j) := Finset.sum_comm
      _ = ∑ j : Fin r, ∑ i : Fin m, v j * (M i j * u i) := by
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = ∑ j : Fin r, v j * (∑ i : Fin m, M i j * u i) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mul_sum]
      _ = ∑ j : Fin r, v j * ((M.transpose).mulVec u j) := by
              apply Finset.sum_congr rfl
              intro j hj
              congr 1
  have h_top_exists : ∃ S : Finset (Fin L), S.card = s ∧
      (∀ j : Fin L, j ∉ S → ∀ i : Fin L, i ∈ S → |h j| ≤ |h i|) := by
    have htop_aux : ∀ N : ℕ, ∀ U : Finset (Fin L), U.card = N →
        ∀ k : ℕ, k ≤ U.card →
        ∃ S : Finset (Fin L), S ⊆ U ∧ S.card = k ∧
          (∀ j ∈ U, j ∉ S → ∀ i ∈ S, |h j| ≤ |h i|) := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro U hcard k hk
        by_cases hk0 : k = 0
        · refine ⟨∅, by simp, by simp [hk0], ?_⟩
          intro j hj hjn i hi
          simp at hi
        · have hUne : U.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hUe
            subst U
            simp at hk
            omega
          obtain ⟨m, hmU, hmax⟩ :=
            Finset.exists_max_image U (fun j : Fin L => |h j|) hUne
          have hce : (U.erase m).card + 1 = U.card :=
            Finset.card_erase_add_one hmU
          have hcard_lt : (U.erase m).card < N := by omega
          have hk' : k - 1 ≤ (U.erase m).card := by omega
          obtain ⟨S, hSub, hScard, hStop⟩ :=
            ih (U.erase m).card hcard_lt (U.erase m) rfl (k - 1) hk'
          have hm_notS : m ∉ S := by
            intro hmS
            exact (Finset.mem_erase.mp (hSub hmS)).1 rfl
          refine ⟨insert m S, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxm | hxS
            · subst x
              exact hmU
            · exact Finset.mem_of_mem_erase (hSub hxS)
          · rw [Finset.card_insert_of_notMem hm_notS, hScard]
            omega
          · intro j hjU hjnotS i hiS
            rcases Finset.mem_insert.mp hiS with him | hiS'
            · subst i
              exact hmax j hjU
            · have hj_erase : j ∈ U.erase m := by
                refine Finset.mem_erase.mpr ⟨?_, hjU⟩
                intro hjm
                apply hjnotS
                simp [hjm]
              have hj_notS' : j ∉ S := by
                intro hjS
                apply hjnotS
                exact Finset.mem_insert_of_mem hjS
              exact hStop j hj_erase hj_notS' i hiS'
    obtain ⟨S, hSub, hScard, hStop⟩ :=
      htop_aux (Finset.univ.card) (Finset.univ : Finset (Fin L)) rfl s
        (by simpa using hs_le)
    exact ⟨S, hScard, fun j hj i hi => hStop j (Finset.mem_univ j) hj i hi⟩
  obtain ⟨S, hS_card, hS_top⟩ := h_top_exists
  let hPlus : Fin L → ℝ := fun j => if j ∈ S then h j else 0
  let hMinus : Fin L → ℝ := fun j => if j ∈ S then 0 else h j
  have h_decomp : h = hPlus + hMinus := by
    funext j
    by_cases hj : j ∈ S <;> simp [hPlus, hMinus, hj]
  have h_cone : Statlib.HighDim.Vocabulary.l1Norm hMinus ≤
      2 * Statlib.HighDim.Vocabulary.l1Norm hPlus := by
    let F : Finset (Fin L) := Finset.univ
    let T : Finset (Fin L) := F.filter (fun j => alphaStar j ≠ 0)
    have hT_card : T.card = s := by
      simpa [T, F, supportCard] using hs_card.symm
    have l2_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ),
        0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
      intro m v
      simp only [Statlib.HighDim.Vocabulary.l2NormSq]
      exact Finset.sum_nonneg (fun i hi => sq_nonneg (v i))
    have l1_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ),
        0 ≤ Statlib.HighDim.Vocabulary.l1Norm v := by
      intro m v
      simp only [Statlib.HighDim.Vocabulary.l1Norm]
      exact Finset.sum_nonneg (fun i hi => abs_nonneg (v i))
    have h_l1_hPlus : Statlib.HighDim.Vocabulary.l1Norm hPlus =
        ∑ j ∈ S, |h j| := by
      calc
        Statlib.HighDim.Vocabulary.l1Norm hPlus =
            ∑ j : Fin L, |if j ∈ S then h j else 0| := by
              simp [Statlib.HighDim.Vocabulary.l1Norm, hPlus]
        _ = ∑ j : Fin L, if j ∈ S then |h j| else 0 := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjm : j ∈ S <;> simp [hjm]
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin L => j ∈ S), |h j| := by
              rw [Finset.sum_filter]
        _ = ∑ j ∈ S, |h j| := by simp
    have h_l1_hMinus : Statlib.HighDim.Vocabulary.l1Norm hMinus =
        ∑ j ∈ F \ S, |h j| := by
      calc
        Statlib.HighDim.Vocabulary.l1Norm hMinus =
            ∑ j : Fin L, |if j ∈ S then 0 else h j| := by
              simp [Statlib.HighDim.Vocabulary.l1Norm, hMinus]
        _ = ∑ j : Fin L, if j ∈ S then 0 else |h j| := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjm : j ∈ S <;> simp [hjm]
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin L => j ∉ S), |h j| := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjm : j ∈ S <;> simp [hjm]
        _ = ∑ j ∈ F \ S, |h j| := by
              have hset : Finset.univ.filter (fun j : Fin L => j ∉ S) = F \ S := by
                ext j
                simp [F]
              rw [hset]
    have h_l1_h : Statlib.HighDim.Vocabulary.l1Norm h =
        Statlib.HighDim.Vocabulary.l1Norm hPlus +
          Statlib.HighDim.Vocabulary.l1Norm hMinus := by
      calc
        Statlib.HighDim.Vocabulary.l1Norm h =
            ∑ j : Fin L, |h j| := by
              simp [Statlib.HighDim.Vocabulary.l1Norm]
        _ = ∑ j : Fin L, |hPlus j + hMinus j| := by
              simp [h_decomp]
        _ = ∑ j : Fin L, (|hPlus j| + |hMinus j|) := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjm : j ∈ S <;> simp [hPlus, hMinus, hjm]
        _ = Statlib.HighDim.Vocabulary.l1Norm hPlus +
              Statlib.HighDim.Vocabulary.l1Norm hMinus := by
              simp [Statlib.HighDim.Vocabulary.l1Norm, Finset.sum_add_distrib]
    have sum_card_le : ∀ (k : ℕ) (U V : Finset (Fin L)),
        U.card = k → U.card ≤ V.card →
        (∀ j ∈ U, ∀ i ∈ V, |h j| ≤ |h i|) →
        (∑ j ∈ U, |h j|) ≤ ∑ i ∈ V, |h i| := by
      intro k
      induction k with
      | zero =>
          intro U V hU hle htop
          have hUe : U = ∅ := Finset.card_eq_zero.mp hU
          subst U
          simpa using Finset.sum_nonneg (s := V)
            (f := fun i : Fin L => |h i|) (fun i hi => abs_nonneg (h i))
      | succ k ih =>
          intro U V hU hle htop
          have hUne : U.Nonempty := by
            rw [← Finset.card_pos]
            omega
          obtain ⟨j0, hj0⟩ := hUne
          have hVpos : 0 < V.card := by omega
          obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hVpos
          have hUerase : (U.erase j0).card = k := by
            have hc := Finset.card_erase_add_one hj0
            omega
          have hVerase_ge : (U.erase j0).card ≤ (V.erase i0).card := by
            have hc := Finset.card_erase_add_one hi0
            omega
          have htop' : ∀ j ∈ U.erase j0, ∀ i ∈ V.erase i0,
              |h j| ≤ |h i| := by
            intro j hj i hi
            exact htop j (Finset.mem_of_mem_erase hj)
              i (Finset.mem_of_mem_erase hi)
          have ihres := ih (U.erase j0) (V.erase i0) hUerase hVerase_ge htop'
          have hsumU : (∑ j ∈ U, |h j|) =
              |h j0| + ∑ j ∈ U.erase j0, |h j| :=
            (Finset.add_sum_erase U (fun j : Fin L => |h j|) hj0).symm
          have hsumV : (∑ i ∈ V, |h i|) =
              |h i0| + ∑ i ∈ V.erase i0, |h i| :=
            (Finset.add_sum_erase V (fun j : Fin L => |h j|) hi0).symm
          rw [hsumU, hsumV]
          have hhead := htop j0 hj0 i0 hi0
          linarith
    have hsum_T_le_S : (∑ j ∈ T, |h j|) ≤ ∑ j ∈ S, |h j| := by
      have hcard_diff : (T \ S).card = (S \ T).card := by
        have h1 := Finset.card_inter_add_card_sdiff T S
        have h2 := Finset.card_inter_add_card_sdiff S T
        have hi : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
        rw [hT_card] at h1
        rw [hS_card] at h2
        omega
      have hpair : (∑ j ∈ T \ S, |h j|) ≤ ∑ j ∈ S \ T, |h j| := by
        refine sum_card_le (T \ S).card (T \ S) (S \ T) rfl ?_ ?_
        · omega
        · intro j hj i hi
          exact hS_top j (Finset.mem_sdiff.mp hj).2 i (Finset.mem_sdiff.mp hi).1
      have hsplitT : (∑ j ∈ T, |h j|) =
          (∑ j ∈ T \ S, |h j|) + ∑ j ∈ T ∩ S, |h j| := by
        have hs := Finset.sum_sdiff (s₁ := T ∩ S) (s₂ := T)
          (f := fun j : Fin L => |h j|) (Finset.inter_subset_left)
        have hd : T \ (T ∩ S) = T \ S := by
          ext x
          simp
        rw [hd] at hs
        linarith
      have hsplitS : (∑ j ∈ S, |h j|) =
          (∑ j ∈ S \ T, |h j|) + ∑ j ∈ T ∩ S, |h j| := by
        have hs := Finset.sum_sdiff (s₁ := T ∩ S) (s₂ := S)
          (f := fun j : Fin L => |h j|) (Finset.inter_subset_right)
        have hd : S \ (T ∩ S) = S \ T := by
          ext x
          simp
        rw [hd] at hs
        linarith
      rw [hsplitT, hsplitS]
      linarith
    have hpoint_T : ∀ j ∈ T,
        |alphaStar j| - |alphaHat j| ≤ |h j| := by
      intro j hj
      have h_alphaHat_bounds := abs_le.mp (le_refl |alphaHat j|)
      have h_h_bounds := abs_le.mp (le_refl |h j|)
      have h_eq : alphaStar j = alphaHat j - h j := by simp [h]
      have h_abs_le : |alphaStar j| ≤ |alphaHat j| + |h j| := by
        apply abs_le.mpr
        constructor
        · rw [h_eq]
          linarith [h_alphaHat_bounds.1, h_h_bounds.2]
        · rw [h_eq]
          linarith [h_alphaHat_bounds.2, h_h_bounds.1]
      linarith
    have hpoint_notT : ∀ j ∈ F \ T,
        |alphaStar j| - |alphaHat j| = -|h j| := by
      intro j hj
      have hjnotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      have hnot : alphaStar j = 0 := by
        by_contra hne
        apply hjnotT
        simp [T, F, hne]
      simp [h, hnot]
    have h_l1_diff_sum : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat =
        ∑ j ∈ F, (|alphaStar j| - |alphaHat j|) := by
      simp [Statlib.HighDim.Vocabulary.l1Norm, F, Finset.sum_sub_distrib]
    have hdiff_le_T : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (∑ j ∈ T, |h j|) - ∑ j ∈ F \ T, |h j| := by
      rw [h_l1_diff_sum]
      have hs := Finset.sum_sdiff (s₁ := T) (s₂ := F)
        (f := fun j : Fin L => |alphaStar j| - |alphaHat j|)
        (by intro j hj; exact Finset.mem_univ j)
      have hsumT : (∑ j ∈ T, (|alphaStar j| - |alphaHat j|)) ≤
          ∑ j ∈ T, |h j| :=
        Finset.sum_le_sum (fun j hj => hpoint_T j hj)
      have hsumNotT : (∑ j ∈ F \ T,
          (|alphaStar j| - |alphaHat j|)) =
          -∑ j ∈ F \ T, |h j| := by
        have hc : (∑ j ∈ F \ T,
            (|alphaStar j| - |alphaHat j|)) =
            ∑ j ∈ F \ T, (-|h j|) :=
          Finset.sum_congr rfl (fun j hj => hpoint_notT j hj)
        simpa [Finset.sum_neg_distrib] using hc
      linarith
    have hcompT : (∑ j ∈ F \ T, |h j|) + (∑ j ∈ T, |h j|) =
        ∑ j ∈ F, |h j| := by
      exact Finset.sum_sdiff (s₁ := T) (s₂ := F)
        (f := fun j : Fin L => |h j|) (by intro j hj; exact Finset.mem_univ j)
    have hcompS : (∑ j ∈ F \ S, |h j|) + (∑ j ∈ S, |h j|) =
        ∑ j ∈ F, |h j| := by
      exact Finset.sum_sdiff (s₁ := S) (s₂ := F)
        (f := fun j : Fin L => |h j|) (by intro j hj; exact Finset.mem_univ j)
    have hdiff_le_S : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (∑ j ∈ S, |h j|) - ∑ j ∈ F \ S, |h j| := by
      have hcompare : (∑ j ∈ T, |h j|) - (∑ j ∈ F \ T, |h j|) ≤
          (∑ j ∈ S, |h j|) - (∑ j ∈ F \ S, |h j|) := by
        linarith
      exact le_trans hdiff_le_T hcompare
    have h_l1_diff_le : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        Statlib.HighDim.Vocabulary.l1Norm hPlus -
          Statlib.HighDim.Vocabulary.l1Norm hMinus := by
      rw [h_l1_hPlus, h_l1_hMinus]
      exact hdiff_le_S
    let ATe : Fin L → ℝ := (A.transpose).mulVec e
    have hdot_adj : (∑ i : Fin n, e i * A.mulVec h i) =
        ∑ j : Fin L, h j * ATe j := by
      simpa [ATe] using dot_adj_mat A e h
    have hcoord : ∀ j : Fin L, |ATe j| ≤ ‖ATe‖ := by
      intro j
      simpa [Real.norm_eq_abs] using norm_le_pi_norm ATe j
    have hdot_abs : |∑ j : Fin L, h j * ATe j| ≤
        Statlib.HighDim.Vocabulary.l1Norm h * ‖ATe‖ :=
      Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
        h ATe ‖ATe‖ (norm_nonneg ATe) hcoord
    have hdot_abs' : |∑ i : Fin n, e i * A.mulVec h i| ≤
        ‖ATe‖ * Statlib.HighDim.Vocabulary.l1Norm h := by
      rw [hdot_adj]
      calc
        |∑ j : Fin L, h j * ATe j|
            ≤ Statlib.HighDim.Vocabulary.l1Norm h * ‖ATe‖ := hdot_abs
        _ = ‖ATe‖ * Statlib.HighDim.Vocabulary.l1Norm h := mul_comm _ _
    have hAh_eq : A.mulVec h =
        A.mulVec alphaHat - A.mulVec alphaStar := by
      simp [h, Matrix.mulVec_sub]
    have hdiff_hat : b0 - A.mulVec alphaHat = e - A.mulVec h := by
      rw [hb0_model, hAh_eq]
      abel
    have hdiff_star : b0 - A.mulVec alphaStar = e := by
      rw [hb0_model]
      abel
    have hl2_expand : Statlib.HighDim.Vocabulary.l2NormSq
          (e - A.mulVec h) =
        Statlib.HighDim.Vocabulary.l2NormSq e +
          Statlib.HighDim.Vocabulary.l2NormSq (A.mulVec h) -
            2 * (∑ i : Fin n, e i * A.mulVec h i) := by
      let v : Fin n → ℝ := A.mulVec h
      calc
        Statlib.HighDim.Vocabulary.l2NormSq (e - v)
            = ∑ i : Fin n, (e i - v i) ^ 2 := by
                simp [Statlib.HighDim.Vocabulary.l2NormSq, Pi.sub_apply]
        _ = ∑ i : Fin n, ((e i) ^ 2 + (v i) ^ 2 - 2 * (e i * v i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (∑ i : Fin n, (e i) ^ 2) + (∑ i : Fin n, (v i) ^ 2) -
              2 * (∑ i : Fin n, e i * v i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum]
        _ = Statlib.HighDim.Vocabulary.l2NormSq e +
              Statlib.HighDim.Vocabulary.l2NormSq v -
              2 * (∑ i : Fin n, e i * v i) := by
              simp [Statlib.HighDim.Vocabulary.l2NormSq]
        _ = Statlib.HighDim.Vocabulary.l2NormSq e +
              Statlib.HighDim.Vocabulary.l2NormSq (A.mulVec h) -
              2 * (∑ i : Fin n, e i * A.mulVec h i) := by
              rfl
    have hnegdot_upper : -(∑ i : Fin n, e i * A.mulVec h i) ≤
        lam * (Statlib.HighDim.Vocabulary.l1Norm alphaStar -
          Statlib.HighDim.Vocabulary.l1Norm alphaHat) := by
      have hobj := h_lasso_min alphaStar
      rw [hdiff_hat, hdiff_star, hl2_expand] at hobj
      have hpos := l2_nonneg (A.mulVec h)
      nlinarith
    have hnegdot_upper2 : -(∑ i : Fin n, e i * A.mulVec h i) ≤
        lam * (Statlib.HighDim.Vocabulary.l1Norm hPlus -
          Statlib.HighDim.Vocabulary.l1Norm hMinus) := by
      have hmul := mul_le_mul_of_nonneg_left h_l1_diff_le hlam_pos.le
      linarith
    have hnoise_div : ‖ATe‖ ≤ lam / 3 := by
      have hnoise' : 3 * ‖ATe‖ ≤ lam := by
        simpa [ATe] using h_noise
      linarith
    have hdot_le : (∑ i : Fin n, e i * A.mulVec h i) ≤
        ‖ATe‖ * Statlib.HighDim.Vocabulary.l1Norm h :=
      (abs_le.mp hdot_abs').2
    have hneg_ge : -(‖ATe‖ * Statlib.HighDim.Vocabulary.l1Norm h) ≤
        -(∑ i : Fin n, e i * A.mulVec h i) := by linarith
    have hmul_bound : ‖ATe‖ * Statlib.HighDim.Vocabulary.l1Norm h ≤
        (lam / 3) * Statlib.HighDim.Vocabulary.l1Norm h :=
      mul_le_mul_of_nonneg_right hnoise_div (l1_nonneg h)
    have hneg_lower : -(lam / 3 * Statlib.HighDim.Vocabulary.l1Norm h) ≤
        -(∑ i : Fin n, e i * A.mulVec h i) := by linarith
    have hraw : -(lam / 3 * (Statlib.HighDim.Vocabulary.l1Norm hPlus +
          Statlib.HighDim.Vocabulary.l1Norm hMinus)) ≤
        lam * (Statlib.HighDim.Vocabulary.l1Norm hPlus -
          Statlib.HighDim.Vocabulary.l1Norm hMinus) := by
      rw [← h_l1_h]
      linarith
    have hscaled : lam * (-(Statlib.HighDim.Vocabulary.l1Norm hPlus +
          Statlib.HighDim.Vocabulary.l1Norm hMinus) / 3) ≤
        lam * (Statlib.HighDim.Vocabulary.l1Norm hPlus -
          Statlib.HighDim.Vocabulary.l1Norm hMinus) := by
      convert hraw using 1
      ring
    have hplain := (mul_le_mul_iff_of_pos_left hlam_pos).mp hscaled
    linarith
  have h_top_error := (lasso_top_s_error_28c275d5 n L hn hL A b0 e
    alphaStar alphaHat lam 3 hlam_pos (by norm_num) s hs_pos hs_le
    hb0_model (by rw [hs_card]) h_noise h_lasso_min S hS_card hS_top hRIP_A).2 rfl
  have h_sparse_nuisance := sparse_polytope_nuisance_estimate_2f181051 n L hn hL
    (Phat * Z) s hs_pos hs_le h hPlus hMinus h_decomp
    ⟨S, hS_card,
      (by intro j hj; simp [hPlus, hMinus, hj]),
      (by intro j hj; simp [hPlus, hMinus, hj]),
      (by intro j hj k hk; exact hS_top k hk j hj)⟩ h_cone
  have h_beta_eq : betaHat = betaStar +
      (∑ j : Fin n, hatD j * eps j) / Statlib.HighDim.Vocabulary.l2NormSq hatD -
      (∑ j : Fin n, hatD j * Z.mulVec h j) /
        Statlib.HighDim.Vocabulary.l2NormSq hatD := by
    have hPZ_D : PZ.mulVec D = hatD := by
      simpa [PZ, orthProj] using h_hatD.symm
    let w : Fin n → ℝ := PZ.mulVec (Y - Z.mulVec alphaHat)
    let c : ℝ := (∑ i : Fin n, hatD i * w i) / sD
    have hdot_w_comm : (∑ i : Fin n, w i * hatD i) =
        (∑ i : Fin n, hatD i * w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have homega : (∑ i : Fin n, (w i - c * hatD i) * hatD i) = 0 := by
      calc
        (∑ i : Fin n, (w i - c * hatD i) * hatD i)
            = ∑ i : Fin n, (w i * hatD i - c * (hatD i * hatD i)) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = (∑ i : Fin n, w i * hatD i) -
              c * (∑ i : Fin n, hatD i * hatD i) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (∑ i : Fin n, w i * hatD i) - c * sD := by rw [hdot_self]
        _ = (∑ i : Fin n, hatD i * w i) - c * sD := by rw [hdot_w_comm]
        _ = 0 := by
              simp only [c]
              field_simp [hsD_pos.ne']
              ring
    have hnorm_decomp : ∀ b : ℝ,
        Statlib.HighDim.Vocabulary.l2NormSq (w - b • hatD) =
          Statlib.HighDim.Vocabulary.l2NormSq (w - c • hatD) + (b - c) ^ 2 * sD := by
      intro b
      let u : Fin n → ℝ := w - c • hatD
      have hu_orth : (∑ i : Fin n, u i * hatD i) = 0 := by
        simpa [u] using homega
      have hpoint : w - b • hatD = u + (c - b) • hatD := by
        ext i
        simp [u]
        ring
      have hsum_sq : (∑ i : Fin n, (u i + (c - b) * hatD i) ^ 2) =
          (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * sD := by
        calc
          (∑ i : Fin n, (u i + (c - b) * hatD i) ^ 2)
              = ∑ i : Fin n, ((u i) ^ 2 + 2 * (c - b) * (u i * hatD i) +
                    (c - b) ^ 2 * (hatD i) ^ 2) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = (∑ i : Fin n, (u i) ^ 2) +
                ∑ i : Fin n, 2 * (c - b) * (u i * hatD i) +
                ∑ i : Fin n, (c - b) ^ 2 * (hatD i) ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (∑ i : Fin n, (u i) ^ 2) +
                2 * (c - b) * (∑ i : Fin n, u i * hatD i) +
                (c - b) ^ 2 * (∑ i : Fin n, hatD i * hatD i) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
                  simp only [sq]
          _ = (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * sD := by
                  rw [hu_orth, hdot_self]
                  ring
      calc
        Statlib.HighDim.Vocabulary.l2NormSq (w - b • hatD)
            = Statlib.HighDim.Vocabulary.l2NormSq (u + (c - b) • hatD) := by
                rw [hpoint]
        _ = ∑ i : Fin n, (u i + (c - b) * hatD i) ^ 2 := by
              simp [Statlib.HighDim.Vocabulary.l2NormSq, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
        _ = (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * sD := hsum_sq
        _ = Statlib.HighDim.Vocabulary.l2NormSq (w - c • hatD) +
              (b - c) ^ 2 * sD := by
              have hu_l2 : Statlib.HighDim.Vocabulary.l2NormSq (w - c • hatD) =
                  ∑ i : Fin n, (u i) ^ 2 := by
                simp [u, Statlib.HighDim.Vocabulary.l2NormSq, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
              rw [hu_l2]
              ring
    have hproj_beta : ∀ b : ℝ,
        PZ.mulVec (Y - Z.mulVec alphaHat - b • D) = w - b • hatD := by
      intro b
      simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hPZ_D]
    have hobj := h_min (alphaHat, c)
    have hobj' :
        (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
            (PZ.mulVec (Y - Z.mulVec alphaHat - betaHat • D)) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
            (PZ.mulVec (Y - Z.mulVec alphaHat - c • D)) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat := by
      change sisViveObjective Z Y D lam (alphaHat, betaHat) ≤
        sisViveObjective Z Y D lam (alphaHat, c) at hobj
      exact hobj
    rw [hproj_beta betaHat, hproj_beta c] at hobj'
    have hle : Statlib.HighDim.Vocabulary.l2NormSq (w - betaHat • hatD) ≤
        Statlib.HighDim.Vocabulary.l2NormSq (w - c • hatD) := by
      linarith
    rw [hnorm_decomp betaHat] at hle
    have hsquare_le : (betaHat - c) ^ 2 * sD ≤ 0 := by linarith
    have hsquare_zero : (betaHat - c) ^ 2 = 0 := by
      nlinarith [sq_nonneg (betaHat - c)]
    have hbeta_c : betaHat = c := by
      have hzero := sq_eq_zero_iff.mp hsquare_zero
      linarith
    have hdot_PZ : (∑ i : Fin n, hatD i * PZ.mulVec eps i) =
        (∑ i : Fin n, hatD i * eps i) := by
      calc
        (∑ i : Fin n, hatD i * PZ.mulVec eps i)
            = ∑ j : Fin n, eps j * ((PZ.transpose).mulVec hatD j) :=
                dot_adj_mat PZ hatD eps
        _ = ∑ j : Fin n, eps j * (PZ.mulVec hatD j) := by rw [hPZ_symm]
        _ = ∑ j : Fin n, eps j * hatD j := by rw [hPZ_hatD]
        _ = ∑ j : Fin n, hatD j * eps j := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
    have hw : w = betaStar • hatD - Z.mulVec h + PZ.mulVec eps := by
      change PZ.mulVec (Y - Z.mulVec alphaHat) = _
      rw [h_model]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hPZ_mul_Z, hPZ_D]
      have hZh : Z.mulVec h =
          Z.mulVec alphaHat - Z.mulVec alphaStar := by
        simp [h, Matrix.mulVec_sub]
      rw [hZh]
      abel
    have hsum_w : (∑ i : Fin n, hatD i * w i) =
        betaStar * sD - (∑ i : Fin n, hatD i * Z.mulVec h i) +
          (∑ i : Fin n, hatD i * eps i) := by
      rw [hw]
      calc
        (∑ i : Fin n, hatD i *
            (betaStar • hatD - Z.mulVec h + PZ.mulVec eps) i)
            = ∑ i : Fin n, (betaStar * (hatD i * hatD i) -
                  hatD i * Z.mulVec h i + hatD i * PZ.mulVec eps i) := by
                apply Finset.sum_congr rfl
                intro i hi
                simp [Pi.smul_apply, smul_eq_mul]
                ring
        _ = (∑ i : Fin n, betaStar * (hatD i * hatD i)) -
              (∑ i : Fin n, hatD i * Z.mulVec h i) +
              (∑ i : Fin n, hatD i * PZ.mulVec eps i) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = betaStar * (∑ i : Fin n, hatD i * hatD i) -
              (∑ i : Fin n, hatD i * Z.mulVec h i) +
              (∑ i : Fin n, hatD i * PZ.mulVec eps i) := by
                rw [← Finset.mul_sum]
        _ = betaStar * sD - (∑ i : Fin n, hatD i * Z.mulVec h i) +
              (∑ i : Fin n, hatD i * eps i) := by
                rw [hdot_self, hdot_PZ]
    have hc_eq : c = betaStar +
        (∑ j : Fin n, hatD j * eps j) / sD -
        (∑ j : Fin n, hatD j * Z.mulVec h j) / sD := by
      change (∑ i : Fin n, hatD i * w i) / sD = _
      rw [hsum_w]
      field_simp [hsD_pos.ne']
      ring
    rw [hbeta_c, hc_eq]
  have h_proj_norm_eq :
      |∑ j : Fin n, hatD j * Z.mulVec h j| /
          Statlib.HighDim.Vocabulary.l2NormSq hatD =
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hatD) := by
    let d : ℝ := ∑ j : Fin n, hatD j * Z.mulVec h j
    have hB_form : (Phat * Z).mulVec h = (d / sD) • hatD := by
      rw [← Matrix.mulVec_mulVec h Phat Z]
      exact hproj_mulVec (Z.mulVec h)
    have hl2_smul : ∀ c0 : ℝ,
        Statlib.HighDim.Vocabulary.l2NormSq (c0 • hatD) = c0 ^ 2 * sD := by
      intro c0
      calc
        Statlib.HighDim.Vocabulary.l2NormSq (c0 • hatD)
            = ∑ i : Fin n, (c0 * hatD i) ^ 2 := by
                simp [Statlib.HighDim.Vocabulary.l2NormSq, Pi.smul_apply, smul_eq_mul]
        _ = ∑ i : Fin n, c0 ^ 2 * (hatD i * hatD i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = c0 ^ 2 * (∑ i : Fin n, hatD i * hatD i) := by
              rw [Finset.mul_sum]
        _ = c0 ^ 2 * sD := by rw [hdot_self]
    have hl2_B : Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h) =
        d ^ 2 / sD := by
      rw [hB_form, hl2_smul]
      field_simp [hsD_pos.ne']
    have hsqrt_B :
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) =
          |d| / Real.sqrt sD := by
      rw [hl2_B, Real.sqrt_div (sq_nonneg d), Real.sqrt_sq_eq_abs]
    have hsqrtsq : Real.sqrt sD * Real.sqrt sD = sD :=
      Real.mul_self_sqrt hsD_pos.le
    change |d| / sD =
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
        Real.sqrt sD
    rw [hsqrt_B, div_div, hsqrtsq]
  have hDA_ge_D0 : 2 * ripLower A (2 * s) - ripUpper A (2 * s) ≥
      2 * ripLower Z (2 * s) - ripUpper Z (2 * s) -
        2 * ripUpper (Phat * Z) (2 * s) := by
    linarith [hA_transfer.1, hA_transfer.2]
  have hDA_pos : 0 < 2 * ripLower A (2 * s) - ripUpper A (2 * s) := by
    linarith
  let U : ℝ := ripUpper (Phat * Z) (2 * s)
  let D0 : ℝ := 2 * ripLower Z (2 * s) - ripUpper Z (2 * s) -
    2 * ripUpper (Phat * Z) (2 * s)
  have hD0_pos' : 0 < D0 := by
    simpa [D0] using hD0_pos
  have hDA_ge_D0' : 2 * ripLower A (2 * s) - ripUpper A (2 * s) ≥ D0 := by
    simpa [D0] using hDA_ge_D0
  have h_top_error' : Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hPlus) ≤
      ((4 : ℝ) / 3 * lam * Real.sqrt (s : ℝ)) /
        (2 * ripLower A (2 * s) - ripUpper A (2 * s)) := by
    simpa [hPlus, h] using h_top_error
  have hquot_D0 :
      (((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) /
          (2 * ripLower A (2 * s) - ripUpper A (2 * s)) ≤
        (((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) / D0 := by
    gcongr
  have hplus_D0 : Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hPlus) ≤
      (((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) / D0 :=
    le_trans h_top_error' hquot_D0
  have h_sparse_bound :
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) ≤
        Real.sqrt (5 * U) *
          ((((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) / D0) := by
    refine le_trans h_sparse_nuisance ?_
    exact mul_le_mul_of_nonneg_left hplus_D0 (Real.sqrt_nonneg _)
  have hsR_nonneg : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsqrt_combine : Real.sqrt (5 * U) * Real.sqrt (s : ℝ) =
      Real.sqrt (5 : ℝ) * Real.sqrt ((s : ℝ) * U) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) U]
    rw [Real.sqrt_mul hsR_nonneg U]
    ring
  have hsparse_final :
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) ≤
        (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
          Real.sqrt ((s : ℝ) * U)) / D0) := by
    refine le_trans h_sparse_bound ?_
    have heq :
        Real.sqrt (5 * U) * ((((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) / D0) =
          (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
            Real.sqrt ((s : ℝ) * U)) / D0) := by
      calc
        Real.sqrt (5 * U) * ((((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ)) / D0)
            = ((((4 : ℝ) / 3) * lam) / D0) *
                (Real.sqrt (5 * U) * Real.sqrt (s : ℝ)) := by ring
        _ = ((((4 : ℝ) / 3) * lam) / D0) *
                (Real.sqrt (5 : ℝ) * Real.sqrt ((s : ℝ) * U)) := by
              rw [hsqrt_combine]
        _ = (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
                Real.sqrt ((s : ℝ) * U)) / D0) := by ring
    rw [heq]
  let E : ℝ := ∑ i : Fin n, hatD i * eps i
  let Zh : ℝ := ∑ j : Fin n, hatD j * Z.mulVec h j
  have h_beta_eq_sD : betaHat = betaStar + E / sD - Zh / sD := by
    simpa [E, Zh, sD] using h_beta_eq
  have hdiff_eq : betaHat - betaStar = E / sD - Zh / sD := by
    linarith
  have htri : |E / sD - Zh / sD| ≤ |E| / sD + |Zh| / sD := by
    have ha := abs_le.mp (le_refl |E / sD|)
    have hb := abs_le.mp (le_refl |Zh / sD|)
    have hC : |E / sD - Zh / sD| ≤ |E / sD| + |Zh / sD| := by
      apply abs_le.mpr
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    simpa [abs_div, abs_of_pos hsD_pos] using hC
  have h_zh_norm : |Zh| / sD =
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
        Real.sqrt sD := by
    simpa [Zh, sD] using h_proj_norm_eq
  have hbeta_abs1 : |betaHat - betaStar| ≤ |E| / sD + |Zh| / sD := by
    rw [hdiff_eq]
    exact htri
  have hbeta_abs2 : |betaHat - betaStar| ≤ |E| / sD +
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
        Real.sqrt sD := by
    calc
      |betaHat - betaStar| ≤ |E| / sD + |Zh| / sD := hbeta_abs1
      _ = |E| / sD +
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
            Real.sqrt sD := by rw [h_zh_norm]
  have hdiv_bound :
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
          Real.sqrt sD ≤
        (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
          Real.sqrt ((s : ℝ) * U)) / D0) / Real.sqrt sD := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsparse_final
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hfinal : |betaHat - betaStar| ≤
      |E| / sD +
        (1 / Real.sqrt sD) *
          (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
            Real.sqrt ((s : ℝ) * U)) / D0) := by
    calc
      |betaHat - betaStar| ≤ |E| / sD +
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq ((Phat * Z).mulVec h)) /
            Real.sqrt sD := hbeta_abs2
      _ ≤ |E| / sD +
          (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
            Real.sqrt ((s : ℝ) * U)) / D0) / Real.sqrt sD := by
            linarith [hdiv_bound]
      _ = |E| / sD +
          (1 / Real.sqrt sD) *
            (((((4 : ℝ) / 3) * Real.sqrt (5 : ℝ) * lam) *
              Real.sqrt ((s : ℝ) * U)) / D0) := by ring
  simpa [E, sD, U, D0, Phat] using hfinal
  /- @proof-region region.root.5303500a2a97 end -/

end Statlib.Imported

-- Paper root revision b50ba2fb-83f1-4b5e-955f-bafe03659fe6

