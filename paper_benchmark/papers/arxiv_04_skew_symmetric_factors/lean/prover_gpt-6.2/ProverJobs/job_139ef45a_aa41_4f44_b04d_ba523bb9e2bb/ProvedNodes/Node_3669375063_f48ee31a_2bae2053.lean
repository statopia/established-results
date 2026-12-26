import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem skew_spectral_reflection_f48ee31a : ∀ {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hSkew : ∀ a b : Fin n, A b a = -A a b),
    (∀ j : ℕ, j < n →
      skewSpikeEigenvalue A hSkew true j = -skewSpikeEigenvalue A hSkew false j) ∧
    ‖skewSpikeTimesI A‖ = skewSpikeEigenvalue A hSkew false 0 := by
  /- @proof-region region.target-node.session.905b8edacdbad29e begin -/
  intro n hn A hSkew
  let B := skewSpikeTimesI A
  let hB : B.IsHermitian := skewSpikeTimesI_isHermitian A hSkew
  let e : Fin n → ℝ := fun j => hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
  have he : Antitone e := by
    intro i j hij
    exact hB.eigenvalues₀_antitone (show Fin.cast (Fintype.card_fin n).symm i ≤
      Fin.cast (Fintype.card_fin n).symm j from hij)
  have htrans : B.transpose = -B := by
    ext i j
    change Complex.I * (A j i : ℂ) = -(Complex.I * (A i j : ℂ))
    rw [hSkew i j]
    push_cast
    ring
  let U : Matrix (Fin n) (Fin n) ℂ := ↑hB.eigenvectorUnitary
  let v : Fin n → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have hspec : B = U * Matrix.diagonal v * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hunit : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.property
  have hsim (D : Matrix (Fin n) (Fin n) ℂ) :
      (U * D * star U).charpoly = D.charpoly := by
    rw [Matrix.charpoly_mul_comm (U * D) (star U), ← mul_assoc, hunit, one_mul]
  have hroots (w : Fin n → ℂ) :
      (Matrix.diagonal w).charpoly.roots = Multiset.map w Finset.univ.val := by
    have nz : (∏ i, (Polynomial.X - Polynomial.C (w i))) ≠ 0 := by
      rw [← Matrix.charpoly_diagonal]
      exact (Matrix.charpoly_monic _).ne_zero
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ nz]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hneg : -B = U * Matrix.diagonal (fun i => -v i) * star U := by
    have hd : Matrix.diagonal (fun i => -v i) = -Matrix.diagonal v := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hd, mul_neg, neg_mul, ← hspec]
  have hrootneg : B.charpoly.roots = Multiset.map (fun z : ℂ => -z) B.charpoly.roots := by
    have hchar : (-B).charpoly = B.charpoly := by
      rw [← htrans, Matrix.charpoly_transpose]
    calc
      B.charpoly.roots = (-B).charpoly.roots := congrArg Polynomial.roots hchar.symm
      _ = Multiset.map (fun i => -v i) Finset.univ.val := by
        rw [hneg, hsim, hroots]
      _ = Multiset.map (fun z : ℂ => -z) B.charpoly.roots := by
        conv_rhs => rw [hspec, hsim, hroots, Multiset.map_map]
        rfl
  have hcast : Multiset.map (Fin.cast (Fintype.card_fin n).symm)
      (Finset.univ : Finset (Fin n)).val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv)
  have hrealroots : Multiset.map Complex.re B.charpoly.roots =
      Multiset.map e (Finset.univ : Finset (Fin n)).val := by
    rw [hB.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, ← hcast, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    exact Complex.ofReal_re _
  have hreflect : ∀ j : Fin n, e j.rev = -e j := by
    let f : Fin n → ℝ := fun i => -e i.rev
    have hf : Antitone f := by
      intro i j hij
      exact neg_le_neg (he (Fin.rev_le_rev.mpr hij))
    have hrev : Multiset.map Fin.rev (Finset.univ : Finset (Fin n)).val = Finset.univ.val := by
      calc
        _ = Multiset.map (Fin.revPerm : Equiv.Perm (Fin n)) Finset.univ.val :=
          Multiset.map_congr rfl (fun i _ => (Fin.revPerm_apply i).symm)
        _ = _ := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm : Equiv.Perm (Fin n)))
    have hrealneg : Multiset.map Complex.re B.charpoly.roots =
        Multiset.map (fun x : ℝ => -x) (Multiset.map Complex.re B.charpoly.roots) := by
      calc
        _ = Multiset.map Complex.re (Multiset.map (fun z : ℂ => -z) B.charpoly.roots) :=
          congrArg (Multiset.map Complex.re) hrootneg
        _ = _ := by simp only [Multiset.map_map, Function.comp_apply, Complex.neg_re]
    have hmulti : Multiset.map e (Finset.univ : Finset (Fin n)).val =
        Multiset.map f Finset.univ.val := by
      calc
        _ = Multiset.map (fun x : ℝ => -x) (Multiset.map e Finset.univ.val) := by
          simpa only [hrealroots] using hrealneg
        _ = _ := by
          conv_lhs => rw [← hrev, Multiset.map_map, Multiset.map_map]
          rfl
    have hrange : (↑(List.finRange n) : Multiset (Fin n)) = (Finset.univ : Finset (Fin n)).val := by
      apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange n))
        (Finset.nodup _)).mpr
      intro i
      rw [Multiset.mem_coe, ← Finset.mem_def]
      exact iff_of_true (List.mem_finRange i) (Finset.mem_univ i)
    have hperm : (List.ofFn e).Perm (List.ofFn f) := by
      apply Multiset.coe_eq_coe.mp
      simpa only [List.ofFn_eq_map, ← Multiset.map_coe, hrange] using hmulti
    have heq : e = f := List.ofFn_injective
      (List.Perm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr he)
        (List.sortedGE_ofFn_iff.mpr hf) hperm)
    intro i
    simpa [f, Fin.rev_rev] using congrFun heq i.rev
  constructor
  · intro j hj
    simpa [skewSpikeEigenvalue, hj, e, hB, B] using hreflect ⟨j, hj⟩
  · have htop : skewSpikeEigenvalue A hSkew false 0 = e ⟨0, hn⟩ := by
      simp [skewSpikeEigenvalue, hn, e, B]
    rw [htop]
    change ‖B‖ = e ⟨0, hn⟩
    have hbound (j : Fin n) : |e j| ≤ e ⟨0, hn⟩ := by
      apply abs_le.mpr
      have hu := he (show (⟨0, hn⟩ : Fin n) ≤ j from Nat.zero_le _)
      have hl := he (show (⟨0, hn⟩ : Fin n) ≤ j.rev from Nat.zero_le _)
      rw [hreflect] at hl
      exact ⟨by linarith, hu⟩
    have hnorm : ‖B‖ = ‖v‖ := by
      have hdiag : ‖Matrix.diagonal v‖ = ‖v‖ := Matrix.l2_opNorm_diagonal v
      letI : CStarRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.instCStarRing
      rw [hspec, ← hdiag]
      calc
        _ = ‖(↑hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal v‖ :=
          CStarRing.norm_mul_coe_unitary _ (star hB.eigenvectorUnitary)
        _ = _ := CStarRing.norm_coe_unitary_mul hB.eigenvectorUnitary _
    rw [hnorm]
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let q : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let p : Fin n ≃ Fin n := q.symm.trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
    have hv (i : Fin n) : ‖v i‖ = |e (p i)| := by
      have harg : Fin.cast (Fintype.card_fin n).symm (p i) = q.symm i := by
        apply Fin.ext
        rfl
      change ‖(hB.eigenvalues i : ℂ)‖ = |hB.eigenvalues₀ (Fin.cast _ (p i))|
      rw [harg, Complex.norm_real, Real.norm_eq_abs]
      rfl
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonempty v).mpr fun i => (hv i).le.trans (hbound (p i))
    · obtain ⟨i, hi⟩ := p.surjective ⟨0, hn⟩
      have h := norm_le_pi_norm v i
      rw [hv, hi] at h
      exact (le_abs_self _).trans h
  /- @proof-region region.target-node.session.905b8edacdbad29e end -/

end Statlib.Imported

