import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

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
theorem statopia_math_node_1689210389_7257604f : ∀ (c t h : ℝ) (hc : 0 ≤ c) (Θ : Net)
    (hD : Θ.D = 1) (hp0 : Θ.p 0 = 2) (hp1 : Θ.p 1 = 4) (hp2 : Θ.p 2 = 3)
    (hW0 : ∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
      Θ.W 0 i j =
        (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
          else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
          else (if (j : ℕ) = 0 then (0 : ℝ) else -c)))
    (hb0 : ∀ (i : Fin (Θ.p 1)),
      Θ.b 0 i =
        (if (i : ℕ) = 0 then (0 : ℝ)
          else if (i : ℕ) = 1 then (0 : ℝ)
          else if (i : ℕ) = 2 then -(c * t) else c * t))
    (hW1 : ∀ (i : Fin (Θ.p 2)) (j : Fin (Θ.p 1)),
      Θ.W 1 i j =
        (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          else if (i : ℕ) = 1 then
            (if (j : ℕ) = 2 then (-1 : ℝ) else if (j : ℕ) = 3 then (-1 : ℝ) else 0)
          else (if (j : ℕ) = 1 then (1 : ℝ) else 0))),
    ssnpFactor Θ 1 ≤ 1 := by
  /- @proof-region region.target-node.session.50ef2d54dd983d68 begin -/
  intro c t h hc Θ hD hp0 hp1 hp2 hW0 hb0 hW1
  have hadm2 : admFamily Θ 2 = {Finset.univ} := by
    simp [admFamily, hD]
  have hadm1 : admFamily Θ 1 = admissible (Θ.W 0) (Θ.b 0) := by
    simp [admFamily, hD]
  have hssnp : ssnpFactor Θ 1
      = sSup {r : ℝ | ∃ J ∈ admissible (Θ.W 0) (Θ.b 0),
          r = opNorm (subMat Θ 1 (Finset.univ : Finset (Fin (Θ.p 2))) J)} := by
    unfold ssnpFactor
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨I, hI, J, hJ, rfl⟩
      rw [hadm2] at hI
      simp only [Set.mem_singleton_iff] at hI
      subst hI
      rw [hadm1] at hJ
      exact ⟨J, hJ, rfl⟩
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨Finset.univ, ?_, J, ?_, rfl⟩
      · rw [hadm2]; simp
      · rw [hadm1]; exact hJ
  have sq_sum_subsingleton : ∀ {n : Type} [Fintype n] (t : n → ℝ),
      (∀ j j', t j ≠ 0 → t j' ≠ 0 → j = j') → (∑ j, t j)^2 = ∑ j, (t j)^2 := by
    intro n _ t ht
    by_cases hex : ∃ j, t j ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle : ∀ b, b ≠ j₀ → t b = 0 := by
        intro b hb
        by_contra h
        exact hb (ht b j₀ h hj₀)
      have h1 : ∑ j, t j = t j₀ :=
        Finset.sum_eq_single j₀ (fun b _ hb => hsingle b hb)
          (fun h => absurd (Finset.mem_univ j₀) h)
      have h2 : ∑ j, (t j)^2 = (t j₀)^2 :=
        Finset.sum_eq_single j₀ (fun b _ hb => by rw [hsingle b hb]; ring)
          (fun h => absurd (Finset.mem_univ j₀) h)
      rw [h1, h2]
    · push_neg at hex
      have h1 : ∑ j, t j = 0 := Finset.sum_eq_zero (fun j _ => hex j)
      have h2 : ∑ j, (t j)^2 = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [hex j]; ring)
      rw [h1, h2]; ring
  have sum_le_one_of : ∀ {m : Type} [Fintype m] (t : m → ℝ),
      (∀ i, t i = 0 ∨ t i = 1) →
      (∀ i i', t i ≠ 0 → t i' ≠ 0 → i = i') → ∑ i, t i ≤ 1 := by
    intro m _ t h01 hinj
    by_cases hex : ∃ i, t i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsing : ∀ b, b ≠ i₀ → t b = 0 := by
        intro b hb
        by_contra h
        exact hb (hinj b i₀ h hi₀)
      have h1 : ∑ i, t i = t i₀ :=
        Finset.sum_eq_single i₀ (fun b _ hb => hsing b hb)
          (fun h => absurd (Finset.mem_univ i₀) h)
      rw [h1]
      rcases h01 i₀ with h | h
      · exact absurd h hi₀
      · linarith [h]
    · push_neg at hex
      have h1 : ∑ i, t i = 0 := Finset.sum_eq_zero (fun i _ => hex i)
      rw [h1]; norm_num
  have gen : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
      (∀ i j j', A i j ≠ 0 → A i j' ≠ 0 → j = j') →
      (∀ j, ∑ i, (A i j)^2 ≤ 1) →
      ∀ x : n → ℝ, ∑ i, (∑ j, A i j * x j)^2 ≤ ∑ j, (x j)^2 := by
    intro m n _ _ A hrow hcol x
    have hrow2 : ∀ i, (∑ j, A i j * x j)^2 = ∑ j, (A i j * x j)^2 := by
      intro i
      apply sq_sum_subsingleton
      intro j j' hj hj'
      apply hrow i j j'
      · intro h0; exact hj (by rw [h0, zero_mul])
      · intro h0; exact hj' (by rw [h0, zero_mul])
    calc ∑ i, (∑ j, A i j * x j)^2
        = ∑ i, ∑ j, (A i j * x j)^2 := by
          apply Finset.sum_congr rfl; intro i _; exact hrow2 i
      _ = ∑ j, ∑ i, (A i j * x j)^2 := Finset.sum_comm
      _ = ∑ j, (∑ i, (A i j)^2) * x j^2 := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [mul_pow]
      _ ≤ ∑ j, 1 * x j^2 := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = ∑ j, (x j)^2 := by
          apply Finset.sum_congr rfl; intro j _; rw [one_mul]

  have key : ∀ (J : Finset (Fin (Θ.p 1))), J ∈ admissible (Θ.W 0) (Θ.b 0) →
      opNorm (subMat Θ 1 (Finset.univ : Finset (Fin (Θ.p 2))) J) ≤ 1 := by
    intro J hJ
    let A : Matrix (↑(Finset.univ : Finset (Fin (Θ.p 2)))) (↑J) ℝ :=
      subMat Θ 1 (Finset.univ : Finset (Fin (Θ.p 2))) J
    change opNorm A ≤ 1
    have key_sq : ∀ (i : ↑(Finset.univ : Finset (Fin (Θ.p 2)))) (j : ↑J),
        A i j ^ 2 = if (i.1:ℕ) = (if (j.1:ℕ)=0 then 0 else if (j.1:ℕ)=1 then 2 else 1) then (1:ℝ) else 0 := by
      intro i j
      have hi : (i.1:ℕ) = 0 ∨ (i.1:ℕ) = 1 ∨ (i.1:ℕ) = 2 := by
        have h1 : (i.1:ℕ) < Θ.p 2 := i.1.2; omega
      have hj4 : (j.1:ℕ) = 0 ∨ (j.1:ℕ) = 1 ∨ (j.1:ℕ) = 2 ∨ (j.1:ℕ) = 3 := by
        have h1 : (j.1:ℕ) < Θ.p 1 := j.1.2; omega
      rw [show A i j = Θ.W 1 i.1 j.1 from rfl, hW1 i.1 j.1]
      rcases hi with h|h|h <;> rcases hj4 with k|k|k|k <;> rw [h, k] <;> norm_num
    have hpair : ∀ (a b : Fin (Θ.p 1)), (a:ℕ)=2 → (b:ℕ)=3 →
        (Θ.W 0 a, Θ.b 0 a) = -(Θ.W 0 b, Θ.b 0 b) := by
      intro a b ha2 hb3
      have hW : Θ.W 0 a = -(Θ.W 0 b) := by
        funext jj
        rw [show (-(Θ.W 0 b)) jj = -(Θ.W 0 b jj) from rfl, hW0 a jj, hW0 b jj, ha2, hb3]
        by_cases h0 : (jj:ℕ) = 0 <;> simp [h0]
      have hb : Θ.b 0 a = -(Θ.b 0 b) := by
        rw [hb0 a, hb0 b, ha2, hb3]; simp
      exact Prod.ext hW hb

    have hrow : ∀ (i : ↑(Finset.univ : Finset (Fin (Θ.p 2)))) (j j' : ↑J),
        A i j ≠ 0 → A i j' ≠ 0 → j = j' := by
      intro i j j' hj hj'
      have hi : (i.1:ℕ) = 0 ∨ (i.1:ℕ) = 1 ∨ (i.1:ℕ) = 2 := by
        have h1 : (i.1:ℕ) < Θ.p 2 := i.1.2; omega
      rcases hi with h0 | h1 | h2
      · have e : ∀ jj : ↑J, A i jj = (if (jj.1:ℕ)=0 then (1:ℝ) else 0) := by
          intro jj
          rw [show A i jj = Θ.W 1 i.1 jj.1 from rfl, hW1 i.1 jj.1, h0]; simp
        have v : (j.1:ℕ)=0 := by
          by_contra hc; exact hj (by rw [e j]; simp [hc])
        have v' : (j'.1:ℕ)=0 := by
          by_contra hc; exact hj' (by rw [e j']; simp [hc])
        exact Subtype.ext (Fin.ext (by omega))
      · have e : ∀ jj : ↑J, A i jj =
            (if (jj.1:ℕ)=2 then (-1:ℝ) else if (jj.1:ℕ)=3 then (-1:ℝ) else 0) := by
          intro jj
          rw [show A i jj = Θ.W 1 i.1 jj.1 from rfl, hW1 i.1 jj.1, h1]; simp
        have v : (j.1:ℕ)=2 ∨ (j.1:ℕ)=3 := by
          by_contra hc; rw [not_or] at hc
          exact hj (by rw [e j]; simp [hc.1, hc.2])
        have v' : (j'.1:ℕ)=2 ∨ (j'.1:ℕ)=3 := by
          by_contra hc; rw [not_or] at hc
          exact hj' (by rw [e j']; simp [hc.1, hc.2])
        rcases v with v | v <;> rcases v' with v' | v'
        · exact Subtype.ext (Fin.ext (by omega))
        · exfalso
          have hne : j.1 ≠ j'.1 := by intro he; rw [he] at v; omega
          exact (hJ j.1 j.2 j'.1 j'.2 hne) (hpair j.1 j'.1 v v')
        · exfalso
          have hne : j.1 ≠ j'.1 := by intro he; rw [he] at v; omega
          exact (hJ j.1 j.2 j'.1 j'.2 hne) (by rw [hpair j'.1 j.1 v' v]; simp)
        · exact Subtype.ext (Fin.ext (by omega))
      · have e : ∀ jj : ↑J, A i jj = (if (jj.1:ℕ)=1 then (1:ℝ) else 0) := by
          intro jj
          rw [show A i jj = Θ.W 1 i.1 jj.1 from rfl, hW1 i.1 jj.1, h2]; simp
        have v : (j.1:ℕ)=1 := by
          by_contra hc; exact hj (by rw [e j]; simp [hc])
        have v' : (j'.1:ℕ)=1 := by
          by_contra hc; exact hj' (by rw [e j']; simp [hc])
        exact Subtype.ext (Fin.ext (by omega))
    have hcol : ∀ j : ↑J, ∑ i, (A i j)^2 ≤ 1 := by
      intro j
      apply sum_le_one_of (t := fun i => (A i j)^2)
      · intro i
        rw [key_sq i j]; split_ifs <;> simp
      · intro i i' hi hi'
        have h1 : (i.1:ℕ) = (if (j.1:ℕ)=0 then 0 else if (j.1:ℕ)=1 then 2 else 1) := by
          by_contra hc
          rw [key_sq i j, if_neg hc] at hi
          exact hi rfl
        have h2 : (i'.1:ℕ) = (if (j.1:ℕ)=0 then 0 else if (j.1:ℕ)=1 then 2 else 1) := by
          by_contra hc
          rw [key_sq i' j, if_neg hc] at hi'
          exact hi' rfl
        exact Subtype.ext (Fin.ext (h1.trans h2.symm))
    unfold opNorm
    apply ContinuousLinearMap.opNorm_le_bound
    · norm_num
    · intro x
      have hLx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
          = WithLp.toLp 2 (A.mulVec x.ofLp) := by
        rw [LinearMap.coe_toContinuousLinearMap']
        exact Matrix.toEuclideanLin_apply A x
      have hnv : ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖
          = Real.sqrt (∑ i, (A.mulVec x.ofLp i)^2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      have hnx : ‖x‖ = Real.sqrt (∑ j, (x.ofLp j)^2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.norm_eq_abs, sq_abs]
      rw [hLx, hnv, hnx, one_mul]
      apply Real.sqrt_le_sqrt
      simpa only [Matrix.mulVec] using gen A hrow hcol x.ofLp
  rw [hssnp]
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨J, hJ, rfl⟩
  exact key J hJ
  /- @proof-region region.target-node.session.50ef2d54dd983d68 end -/

end Statlib.Imported

