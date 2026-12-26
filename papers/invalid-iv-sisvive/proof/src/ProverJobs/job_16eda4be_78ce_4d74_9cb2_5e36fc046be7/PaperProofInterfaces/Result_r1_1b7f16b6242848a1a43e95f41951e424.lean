import Lean
import ProverJobs.job_paper_5cbd69039d64412b8466e306f4f74ff6.Vocabulary
import ProverJobs.job_paper_5cbd69039d64412b8466e306f4f74ff6.ProvedNodes
import ProverJobs.job_paper_5cbd69039d64412b8466e306f4f74ff6.Base

namespace PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators Matrix

theorem paper_5cbd69039d64412b8466e306f4f74ff6 {m p : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (s1 s2 : ℕ)
    (hs1 : 0 < s1) (hs2 : 0 < s2) :
    sisVIVEROC s1 s2 M ≤ (1 / 2 : ℝ) *
      (sisVIVERIPUpperConstant (s1 + s2) M - sisVIVERIPLowerConstant (s1 + s2) M)
:= by
  /- @proof-region region.root.4195d2761429 begin -/
  classical
  let k := s1 + s2
  let L := sisVIVERIPLowerConstant k M
  let U := sisVIVERIPUpperConstant k M
  let C : ℝ := 1 / 2 * (U - L)
  have hR := rip_endpoint_bounds_957a09fa M k
  have hLU : L ≤ U := hR.1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  change sisVIVEROC s1 s2 M ≤ C
  unfold sisVIVEROC
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro c hc
    exact hc.1
  refine ⟨hC, ?_⟩
  intro x y hx hy hd
  by_cases hx0 : x = 0
  · subst x
    simp [Matrix.mulVec_zero, sisVIVEROCSqNorm]
  by_cases hy0 : y = 0
  · subst y
    simp [Matrix.mulVec_zero, sisVIVEROCSqNorm]
  have qpos (z : Fin p → ℝ) (hz : z ≠ 0) : 0 < sisVIVEROCSqNorm z := by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      apply hz
      funext j
      exact h j
    have hle : (z j)^2 ≤ sisVIVEROCSqNorm z :=
      Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)
    exact (sq_pos_of_ne_zero hj).trans_le hle
  let a := Real.sqrt (sisVIVEROCSqNorm x)
  let b := Real.sqrt (sisVIVEROCSqNorm y)
  have ha : 0 < a := Real.sqrt_pos.mpr (qpos x hx0)
  have hb : 0 < b := Real.sqrt_pos.mpr (qpos y hy0)
  let u := a⁻¹ • x
  let v := b⁻¹ • y
  have smul_val {n : ℕ} (c : ℝ) (z : Fin n → ℝ) (j : Fin n) :
      (c • z) j = c * z j := rfl
  have mem_support (z : Fin p → ℝ) (j : Fin p) : j ∈ sisVIVEROCSupport z ↔ z j ≠ 0 := by
    unfold sisVIVEROCSupport
    simp
  have scale_support (c : ℝ) (z : Fin p → ℝ) (hc : c ≠ 0) :
      sisVIVEROCSupport (c • z) = sisVIVEROCSupport z := by
    ext j
    rw [mem_support, mem_support, smul_val]
    constructor
    · intro hj hz
      exact hj (by simp [hz])
    · exact mul_ne_zero hc
  have huS : sisVIVEROCSupport u = sisVIVEROCSupport x :=
    scale_support _ _ (inv_ne_zero ha.ne')
  have hvS : sisVIVEROCSupport v = sisVIVEROCSupport y :=
    scale_support _ _ (inv_ne_zero hb.ne')
  have recover (c : ℝ) (z : Fin p → ℝ) (hc : c ≠ 0) : c • (c⁻¹ • z) = z := by
    funext j
    simp only [smul_val, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hxu : a • u = x := recover a x ha.ne'
  have hyv : b • v = y := recover b y hb.ne'
  have qscale (c : ℝ) (z : Fin p → ℝ) :
      sisVIVEROCSqNorm (c • z) = c^2 * sisVIVEROCSqNorm z := by
    unfold sisVIVEROCSqNorm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_val]
    ring
  have unitq (c : ℝ) (z w : Fin p → ℝ) (hc : 0 < c)
      (h : c • w = z) (hsq : c^2 = sisVIVEROCSqNorm z) :
      sisVIVEROCSqNorm w = 1 := by
    have he := qscale c w
    rw [h, ← hsq] at he
    nlinarith only [he, sq_pos_of_ne_zero hc.ne']
  have hu : sisVIVEROCSqNorm u = 1 :=
    unitq a x u ha hxu (Real.sq_sqrt (qpos x hx0).le)
  have hv : sisVIVEROCSqNorm v = 1 :=
    unitq b y v hb hyv (Real.sq_sqrt (qpos y hy0).le)
  have huv : Disjoint (sisVIVEROCSupport u) (sisVIVEROCSupport v) := by
    rwa [huS, hvS]
  have hprod (j : Fin p) : u j * v j = 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    · have hn := Finset.disjoint_left.mp huv ((mem_support u j).2 hj)
      have hz : v j = 0 := by
        by_contra hh
        exact hn ((mem_support v j).2 hh)
      simp [hz]
  have sparse (z : Fin p → ℝ) (hz : ∀ j, u j = 0 → v j = 0 → z j = 0) :
      (sisVIVEROCSupport z).card ≤ k := by
    calc
      (sisVIVEROCSupport z).card ≤ (sisVIVEROCSupport u ∪ sisVIVEROCSupport v).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_union, mem_support, mem_support]
        by_cases hju : u j = 0
        · right
          exact fun hjv => (mem_support z j).1 hj (hz j hju hjv)
        · exact Or.inl hju
      _ ≤ (sisVIVEROCSupport u).card + (sisVIVEROCSupport v).card := Finset.card_union_le _ _
      _ ≤ k := by rw [huS, hvS]; exact Nat.add_le_add hx hy
  have boundp := hR.2 (u + v) (sparse _ (by
    intro j hj hj'
    change u j + v j = 0
    simp [hj, hj']))
  have boundm := hR.2 (u - v) (sparse _ (by
    intro j hj hj'
    change u j - v j = 0
    simp [hj, hj']))
  have sumq (z : Fin p → ℝ) (hz : ∀ j, (z j)^2 = (u j)^2 + (v j)^2) :
      sisVIVEROCSqNorm z = 2 := by
    calc
      sisVIVEROCSqNorm z = ∑ j : Fin p, ((u j)^2 + (v j)^2) :=
        Finset.sum_congr rfl (fun j _ => hz j)
      _ = sisVIVEROCSqNorm u + sisVIVEROCSqNorm v := Finset.sum_add_distrib
      _ = 2 := by rw [hu, hv]; norm_num
  have qp := sumq (u + v) (by
    intro j
    change (u j + v j)^2 = _
    nlinarith only [hprod j])
  have qm := sumq (u - v) (by
    intro j
    change (u j - v j)^2 = _
    nlinarith only [hprod j])
  rw [qp] at boundp
  rw [qm] at boundm
  let B (z w : Fin p → ℝ) := ∑ i : Fin m, (M.mulVec z) i * (M.mulVec w) i
  have pol : sisVIVEROCSqNorm (M.mulVec (u + v)) - sisVIVEROCSqNorm (M.mulVec (u - v)) =
      4 * B u v := by
    unfold sisVIVEROCSqNorm B
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((M.mulVec u) i + (M.mulVec v) i)^2 -
      ((M.mulVec u) i - (M.mulVec v) i)^2 = _
    ring
  have hB : |B u v| ≤ C := by
    have hpL : L * 2 ≤ sisVIVEROCSqNorm (M.mulVec (u + v)) := boundp.1
    have hpU : sisVIVEROCSqNorm (M.mulVec (u + v)) ≤ U * 2 := boundp.2
    have hmL : L * 2 ≤ sisVIVEROCSqNorm (M.mulVec (u - v)) := boundm.1
    have hmU : sisVIVEROCSqNorm (M.mulVec (u - v)) ≤ U * 2 := boundm.2
    apply abs_le.mpr
    dsimp only [C]
    constructor
    · linarith only [hpL, hmU, pol]
    · linarith only [hmL, hpU, pol]
  have hscale : B x y = (a * b) * B u v := by
    calc
      B x y = B (a • u) (b • v) := by rw [hxu, hyv]
      _ = (a * b) * B u v := by
        unfold B
        rw [Matrix.mulVec_smul M a u, Matrix.mulVec_smul M b v, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [smul_val]
        ring
  change |B x y| ≤ C * a * b
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg ha.le hb.le)]
  calc
    (a * b) * |B u v| ≤ (a * b) * C := mul_le_mul_of_nonneg_left hB (mul_nonneg ha.le hb.le)
    _ = C * a * b := by ring
  /- @proof-region region.root.4195d2761429 end -/

end Statlib.Imported

