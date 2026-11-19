import Lean
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Vocabulary
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Base

namespace PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReluNet))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3190267237_12c0f97d : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1),
    ∃ (wa : ℕ → ℕ) (hwa0 : wa 0 = w 0 + 1) (hwaout : wa (D + 2) = w 0 + 1)
      (Θa : ReluNet (w 0 + 1) (D + 1) wa),
      (∀ k : ℕ, 1 ≤ k → k ≤ D + 1 → wa k ≤ w k + (w 0 + 1)) ∧
      ReluNet.ComputesUpdateOnNonneg Θ hwout (0 : ℝ) wa hwa0 hwaout Θa ∧
      Θa.Balanced (1 : ℝ) ∧
      Θa.rho ≤ 1 := by
  /- @proof-region region.target-node.session.17ed28b6918f0fca begin -/
  intro d D w Θ hD hwout
  let wa : ℕ → ℕ := fun _ => w 0 + 1
  let Θa : ReluNet (w 0 + 1) (D + 1) wa :=
    ⟨fun _ => (1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ), fun _ => 0⟩
  have hwa0 : wa 0 = w 0 + 1 := rfl
  have hwaout : wa (D + 2) = w 0 + 1 := rfl
  have hone : ∀ (m : ℕ) (y : Fin m → ℝ) (i : Fin m),
      (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j * y j) = y i := by
    intro m y i
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro b _ hb
      simp [Matrix.one_apply, Ne.symm hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
    · simp [Matrix.one_apply]
  have hid : ∀ (k : ℕ), k ≤ D + 1 → ∀ (X : Fin (w 0 + 1) → ℝ), (∀ i, 0 ≤ X i) →
      hidVec Θa k X = X := by
    intro k
    induction k with
    | zero =>
      intro hk X hX
      rfl
    | succ k ih =>
      intro hk X hX
      have hk1 : k ≤ D + 1 := by omega
      have hklt : k < D + 1 := by omega
      funext i
      simp only [hidVec]
      rw [dif_pos hklt, ih hk1 X hX]
      have hb : Θa.b ⟨k, Nat.lt_succ_of_lt hklt⟩ i = 0 := rfl
      have hW : Θa.W ⟨k, Nat.lt_succ_of_lt hklt⟩
          = (1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ) := rfl
      rw [hb, add_zero, hW, hone (w 0 + 1) X i]
      simp only [relu, max_eq_left (hX i)]
  have hone2 : ∀ {β : Type} [Fintype β] [DecidableEq β] (y : β → ℝ) (a : β),
      (∑ j : β, (if a = j then (1 : ℝ) else 0) * y j) = y a := by
    intro β _ _ y a
    refine (Finset.sum_eq_single a ?_ ?_).trans ?_
    · intro b _ hb
      simp [Ne.symm hb]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
    · simp
  have hop : ∀ (n : ℕ) (I J : Finset (Fin n)),
      opNorm ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (Subtype.val : ↥I → Fin n) (Subtype.val : ↥J → Fin n)) ≤ 1 := by
    intro n I J
    set A : Matrix ↥I ↥J ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
      (Subtype.val : ↥I → Fin n) (Subtype.val : ↥J → Fin n) with hAdef
    have hA : ∀ (i : ↥I) (j : ↥J), A i j
        = if ((i : Fin n) = (j : Fin n)) then (1 : ℝ) else 0 := by
      intro i j
      rw [hAdef]
      simp [Matrix.one_apply]
    have key : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ), (∑ i : ↥s, g ↑i) = ∑ c ∈ s, g c := by
      intro s g
      show (∑ i ∈ s.attach, g ↑i) = ∑ c ∈ s, g c
      rw [Finset.sum_attach]
    show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ 1
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro x
    rw [one_mul]
    have hfx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
        = WithLp.toLp 2 (A.mulVec x.ofLp) := by
      show (Matrix.toEuclideanLin A) x = WithLp.toLp 2 (A.mulVec x.ofLp)
      exact Matrix.toEuclideanLin_apply A x
    rw [hfx]
    have e1 : ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2
        = ∑ i : ↥I, ‖(A.mulVec x.ofLp) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have e2 : ‖x‖ ^ 2 = ∑ j : ↥J, ‖x.ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    have e3 : ∑ i : ↥I, ‖(A.mulVec x.ofLp) i‖ ^ 2 ≤ ∑ j : ↥J, ‖x.ofLp j‖ ^ 2 := by
      have hstep : ∀ (i : ↥I), (A.mulVec x.ofLp) i
          = if h : (i : Fin n) ∈ J then x.ofLp ⟨(i : Fin n), h⟩ else 0 := by
        intro i
        have hmv : (A.mulVec x.ofLp) i = ∑ j : ↥J, A i j * x.ofLp j := rfl
        rw [hmv]
        by_cases h : (i : Fin n) ∈ J
        · rw [dif_pos h]
          have hAi : ∀ j : ↥J, A i j
              = if ((⟨(i : Fin n), h⟩ : ↥J) = j) then (1 : ℝ) else 0 := by
            intro j
            rw [hA]
            by_cases hji : ((i : Fin n) = (j : Fin n))
            · rw [if_pos hji, if_pos (Subtype.ext hji)]
            · rw [if_neg hji, if_neg (fun hh => hji (congrArg Subtype.val hh))]
          rw [Finset.sum_congr rfl (fun j _ => by rw [hAi j])]
          exact hone2 x.ofLp ⟨(i : Fin n), h⟩
        · rw [dif_neg h]
          have hzero : ∀ j : ↥J, A i j * x.ofLp j = 0 := by
            intro j
            have hne : ¬ ((i : Fin n) = (j : Fin n)) := fun hji => h (hji ▸ j.2)
            rw [hA, if_neg hne, zero_mul]
          rw [Finset.sum_congr rfl (fun j _ => hzero j)]
          simp
      let gdef : Fin n → ℝ := fun c => if h : c ∈ J then ‖x.ofLp ⟨c, h⟩‖ ^ 2 else 0
      have hLI : ∑ i : ↥I, ‖(A.mulVec x.ofLp) i‖ ^ 2 = ∑ c ∈ I, gdef c := by
        trans ∑ i : ↥I, gdef ↑i
        · refine Finset.sum_congr rfl ?_
          intro i _
          rw [hstep i]
          by_cases h : (i : Fin n) ∈ J
          · simp [gdef, h]
          · simp [gdef, h]
        · exact key I gdef
      have hRJ : ∑ j : ↥J, ‖x.ofLp j‖ ^ 2 = ∑ c ∈ J, gdef c := by
        trans ∑ j : ↥J, gdef ↑j
        · refine Finset.sum_congr rfl ?_
          intro j _
          simp [gdef, j.2]
        · exact key J gdef
      have hIJ : ∑ c ∈ I, gdef c ≤ ∑ c ∈ J, gdef c := by
        have hnn : ∀ c : Fin n, 0 ≤ gdef c := by
          intro c
          simp only [gdef]
          split_ifs with hc
          · positivity
          · exact le_refl 0
        have h1 : ∑ c ∈ I, gdef c ≤ ∑ c ∈ (Finset.univ : Finset (Fin n)), gdef c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun c _ _ => hnn c)
        have h2 : ∑ c ∈ (Finset.univ : Finset (Fin n)), gdef c = ∑ c ∈ J, gdef c := by
          refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
          intro c _ hc
          simp only [gdef, dif_neg hc]
        linarith
      linarith [hLI, hRJ, hIJ]

    nlinarith [norm_nonneg (WithLp.toLp 2 (A.mulVec x.ofLp)), norm_nonneg x, e1, e2, e3]
  have hssnp : ∀ k : Fin ((D + 1) + 1), Θa.ssnpFactor k ≤ 1 := by
    intro k
    show ssnp (1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ) (fun _ => (0 : ℝ))
      (Θa.levelIdx k) ≤ 1
    rw [ssnp]
    refine Real.sSup_le ?_ (by norm_num)
    intro r hr
    obtain ⟨I, hI, J, hJ, hrn⟩ := hr
    rw [hrn]
    exact hop (w 0 + 1) I J
  have hssnp0 : ∀ k : Fin ((D + 1) + 1), 0 ≤ Θa.ssnpFactor k := by
    intro k
    show (0 : ℝ) ≤ ssnp (1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ) (fun _ => (0 : ℝ))
      (Θa.levelIdx k)
    rw [ssnp]
    refine Real.sSup_nonneg ?_
    intro r hr
    obtain ⟨I, hI, J, hJ, rfl⟩ := hr
    show (0 : ℝ) ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      ((1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ).submatrix
        (Subtype.val : ↥I → Fin (w 0 + 1)) (Subtype.val : ↥J → Fin (w 0 + 1))))‖
    exact norm_nonneg _

  refine ⟨wa, hwa0, hwaout, Θa, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    show w 0 + 1 ≤ w k + (w 0 + 1)
    omega
  · intro v hv hS i
    have hupd : updateFun Θ hwout (0 : ℝ) v = v := by
      funext x
      refine Fin.cases ?_ ?_ x
      · simp [updateFun]
      · intro j
        simp [updateFun]
    have hout : Θa.output (fun j => v (hwa0 ▸ j)) = (fun j => v (hwa0 ▸ j)) := by
      funext x
      show (∑ j : Fin (wa (D + 1)), Θa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ x j
          * Θa.hidVec (D + 1) (fun j => v (hwa0 ▸ j)) j)
          + Θa.b ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ x = v (hwa0 ▸ x)
      rw [hid (D + 1) le_rfl (fun j => v (hwa0 ▸ j)) (fun j => hv (hwa0 ▸ j))]
      have hb : Θa.b ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ x = 0 := rfl
      have hW : Θa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩
          = (1 : Matrix (Fin (w 0 + 1)) (Fin (w 0 + 1)) ℝ) := rfl
      rw [hb, add_zero, hW]
      exact hone (w 0 + 1) (fun j => v (hwa0 ▸ j)) x
    rw [hout, hupd]
  · refine ⟨?_, ?_, ?_⟩
    · rw [Real.sqrt_one]
      exact hssnp ⟨0, Nat.succ_pos (D + 1)⟩
    · rw [Real.sqrt_one]
      exact hssnp ⟨D + 1, Nat.lt_succ_self (D + 1)⟩
    · intro k h1 h2
      exact hssnp k
  · calc (∏ k : Fin ((D + 1) + 1), Θa.ssnpFactor k)
        ≤ ∏ _k : Fin ((D + 1) + 1), (1 : ℝ) :=
          Finset.prod_le_prod (fun k _ => hssnp0 k) (fun k _ => hssnp k)
      _ = 1 := by simp
  /- @proof-region region.target-node.session.17ed28b6918f0fca end -/

end Statlib.Imported

