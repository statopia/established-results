import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1036250350_1f2f3d66 : ∀ (D : ℕ) (hD : 1 ≤ D) (n : ℕ)
    (hn1 : 1 ≤ n) (hnD : n ≤ D),
    (let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
     let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
     let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
       Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
         if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
         else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
         else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
     let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
       fun (i : Fin (dimfun (l + 1))) =>
         if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
         else if l = D then - (a D) ^ 2
         else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
     let Theta : Net D := ⟨dimfun, Wt, bt⟩
     layerNorm Theta n ≤ (Real.sqrt (4 + (a n) ^ 2) + a n) / 2) := by
  /- @proof-region region.target-node.session.2f4f1143c9c83351 begin -/
  intro D hD n hn1 hnD
  classical
  let df : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
  let af : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
  let WtF : (l : ℕ) → Matrix (Fin (df (l + 1))) (Fin (df l)) ℝ := fun l =>
    Matrix.of (fun (i : Fin (df (l + 1))) (j : Fin (df l)) =>
      if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
      else if l = D then (if j.val = 0 then af D else if j.val = 1 then af D else 1)
      else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
            else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
            else (if j.val = 0 then af l else if j.val = 1 then af l else 1)))
  let btF : (l : ℕ) → Fin (df (l + 1)) → ℝ := fun l =>
    fun (i : Fin (df (l + 1))) =>
      if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
      else if l = D then - (af D) ^ 2
      else (if i.val = 0 then af l / 2 else if i.val = 1 then -(af l / 2) else - (af l) ^ 2)
  let Th : Net D := ⟨df, WtF, btF⟩
  change layerNorm Th n ≤ (Real.sqrt (4 + (af n) ^ 2) + af n) / 2
  have hA0 : (0 : ℝ) ≤ af n := by
    show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n
    positivity
  have hMnn : (0 : ℝ) ≤ (Real.sqrt (4 + (af n) ^ 2) + af n) / 2 := by
    have h1 := Real.sqrt_nonneg (4 + (af n) ^ 2)
    linarith
  rw [layerNorm]
  by_cases hne : ({x : ℝ | ∃ I ∈ fam Th (n + 1), ∃ J ∈ fam Th n, x = subOpNorm (Th.W n) I J} : Set ℝ).Nonempty
  · refine csSup_le hne ?_
    rintro b ⟨I, hI, J, hJ, rfl⟩
    set M : ℝ := (Real.sqrt (4 + (af n) ^ 2) + af n) / 2 with hM
    have hM0 : (0 : ℝ) ≤ M := by
      have h1 := Real.sqrt_nonneg (4 + (af n) ^ 2)
      rw [hM]
      linarith
    have hkey : ∀ s w : ℝ, s ^ 2 + (af n * s + w) ^ 2 ≤ M ^ 2 * (s ^ 2 + w ^ 2) := by
      intro s w
      have hA : (0 : ℝ) < af n := by
        show (0 : ℝ) < (1 / 2 : ℝ) ^ n
        positivity
      let σ : ℝ := Real.sqrt (4 + (af n) ^ 2)
      have hσ : σ = Real.sqrt (4 + (af n) ^ 2) := rfl
      have hσ2 : σ ^ 2 = 4 + (af n) ^ 2 := by
        rw [hσ]
        exact Real.sq_sqrt (by positivity)
      have hM' : M = (σ + af n) / 2 := by
        rw [hM, hσ]
      have hz : (0 : ℝ) < σ - af n := by
        rw [hσ]
        have h2 : Real.sqrt ((af n) ^ 2) < Real.sqrt (4 + (af n) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
        rw [Real.sqrt_sq (le_of_lt hA)] at h2
        linarith
      have hM2 : M ^ 2 = 1 + af n ^ 2 / 2 + af n * σ / 2 := by
        rw [hM']
        nlinarith [hσ2]
      have hz4 : (σ - af n) * (σ + af n) = 4 := by nlinarith [hσ2]
      have hfac : M ^ 2 * (s ^ 2 + w ^ 2) - (s ^ 2 + (af n * s + w) ^ 2)
          = (af n / 2) * ((σ - af n) * s ^ 2 + (σ + af n) * w ^ 2 - 4 * s * w) := by
        rw [hM2]
        ring
      have hid : (σ - af n) * ((σ - af n) * s ^ 2 + (σ + af n) * w ^ 2 - 4 * s * w)
          = ((σ - af n) * s - 2 * w) ^ 2 := by
        nlinarith [hz4]
      have hYnn : (0 : ℝ) ≤ (σ - af n) * s ^ 2 + (σ + af n) * w ^ 2 - 4 * s * w := by
        have hsq : (0 : ℝ) ≤ ((σ - af n) * s - 2 * w) ^ 2 := sq_nonneg _
        have hdiv : (σ - af n) * s ^ 2 + (σ + af n) * w ^ 2 - 4 * s * w
            = ((σ - af n) * s - 2 * w) ^ 2 / (σ - af n) := by
          rw [eq_div_iff (ne_of_gt hz)]
          exact Eq.trans (mul_comm _ _) hid
        rw [hdiv]
        exact div_nonneg hsq (le_of_lt hz)
      have hXnn : (0 : ℝ) ≤ M ^ 2 * (s ^ 2 + w ^ 2) - (s ^ 2 + (af n * s + w) ^ 2) := by
        rw [hfac]
        have h1 : (0 : ℝ) ≤ af n / 2 := by linarith
        exact mul_nonneg h1 hYnn
      linarith [hXnn]
    rw [subOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
    intro x
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    change ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Th.W (m + 1) ↑i ↑j)) x‖ ≤ M * ‖x‖
    have probeC : ∀ (B : Matrix ↥I ↥J ℝ) (v : ↥J → ℝ) (i : ↥I),
        B.mulVec v i = ∑ j, B i j * v j := by
      intro B v i
      rfl
    have hnorm : ∀ (x : EuclideanSpace ℝ ↥J),
        ‖x‖ ^ 2 = ∑ k : Fin (df (m + 1)),
          (if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0) ^ 2 := by
      intro x
      have hpt : ∀ i : ↥J, ‖x.ofLp i‖ ^ 2
          = ‖(if h : (i : Fin (df (m + 1))) ∈ J then x.ofLp ⟨↑i, h⟩ else 0)‖ ^ 2 := by
        intro i
        rw [dif_pos i.2]
      have h2 : (∑ i : ↥J, ‖x.ofLp i‖ ^ 2)
          = ∑ k ∈ J, ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2 := by
        rw [Finset.univ_eq_attach,
          Finset.sum_congr rfl (fun i (_ : i ∈ J.attach) => hpt i)]
        exact Finset.sum_attach J (fun k => ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2)
      have h3 : (∑ k ∈ J, ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2)
          = ∑ k : Fin (df (m + 1)),
              ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2 := by
        rw [Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by
          rw [dif_neg hk]
          simp)]
      have h4 : (∑ k : Fin (df (m + 1)),
            ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2)
          = ∑ k : Fin (df (m + 1)), (if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0) ^ 2 :=
        Finset.sum_congr rfl (fun k _ => by rw [Real.norm_eq_abs, sq_abs])
      calc ‖x‖ ^ 2 = ∑ i : ↥J, ‖x.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
        _ = ∑ k ∈ J, ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2 := h2
        _ = ∑ k : Fin (df (m + 1)),
              ‖(if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0)‖ ^ 2 := h3
        _ = ∑ k : Fin (df (m + 1)), (if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0) ^ 2 := h4
    have hxnormJ : ∀ (y : EuclideanSpace ℝ ↥J), ‖y‖ ^ 2 = ∑ j : ↥J, (y.ofLp j) ^ 2 := by
      intro y
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl (fun j _ => by rw [Real.norm_eq_abs, sq_abs])
    have hxnormI : ∀ (y : EuclideanSpace ℝ ↥I), ‖y‖ ^ 2 = ∑ i : ↥I, (y.ofLp i) ^ 2 := by
      intro y
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
    have hAle : af (m + 1) ≤ 1 / 2 := by
      show (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2
      rw [pow_succ]
      have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := pow_nonneg (by norm_num) m
      nlinarith
    have hA2 : (af (m + 1)) ^ 2 ≤ 1 / 2 := by
      have h1 : (0 : ℝ) ≤ af (m + 1) := hA0
      nlinarith [hAle, h1]
    have h3A : 3 * af (m + 1) ≤ Real.sqrt (4 + (af (m + 1)) ^ 2) := by
      have hsq : (Real.sqrt (4 + (af (m + 1)) ^ 2)) ^ 2 = 4 + (af (m + 1)) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hnn : (0 : ℝ) ≤ Real.sqrt (4 + (af (m + 1)) ^ 2) := Real.sqrt_nonneg _
      exact nonneg_le_nonneg_of_sq_le_sq hnn (by nlinarith [hA2, hsq])
    have hMsq2 : 1 + 2 * (af (m + 1)) ^ 2 ≤ M ^ 2 := by
      have hS2 : (Real.sqrt (4 + (af (m + 1)) ^ 2)) ^ 2 = 4 + (af (m + 1)) ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hM]
      nlinarith [hS2, h3A, hA0, Real.sqrt_nonneg (4 + (af (m + 1)) ^ 2)]


    have castA : ∀ (hh : (m + 1 + 1) - 1 + 1 = m + 1 + 1)
        (X : Finset (Finset (Fin (df ((m + 1 + 1) - 1 + 1))))), (hh ▸ X) = X := by
      intro hh X
      rw [show hh = (rfl : (m + 1 + 1) - 1 + 1 = m + 1 + 1) from Subsingleton.elim hh rfl]
    have castB : ∀ (hh : (m + 1) - 1 + 1 = m + 1)
        (X : Finset (Finset (Fin (df ((m + 1) - 1 + 1))))), (hh ▸ X) = X := by
      intro hh X
      rw [show hh = (rfl : (m + 1) - 1 + 1 = m + 1) from Subsingleton.elim hh rfl]
    have hdZ : df (m + 1) = 3 := by
      show (if m + 1 = 0 then 1 else if m + 1 = D + 1 then 1 else 3) = 3
      rw [if_neg (by omega), if_neg (by omega)]
    have htri : ∀ k : Fin (df (m + 1)),
        k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
      intro k
      have hk : k.val < 3 := by
        have h := k.isLt
        omega
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hc with h | h | h
      · exact Or.inl (Fin.ext (by show k.val = 0; exact h))
      · exact Or.inr (Or.inl (Fin.ext (by show k.val = 1; exact h)))
      · exact Or.inr (Or.inr (Fin.ext (by show k.val = 2; exact h)))
    have hsum_ext : ∀ (g : Fin (df (m + 1)) → ℝ),
        (∑ j : ↥J, g ↑j)
          = ∑ k : Fin (df (m + 1)), (if h : k ∈ J then g k else 0) := by
      intro g
      have hpt : ∀ i : ↥J, g ↑i = (if h : (i : Fin (df (m + 1))) ∈ J then g ↑i else 0) := by
        intro i
        rw [dif_pos i.2]
      have h2 : (∑ i : ↥J, g ↑i) = ∑ k ∈ J, (if h : k ∈ J then g k else 0) := by
        rw [Finset.univ_eq_attach,
          Finset.sum_congr rfl (fun i (_ : i ∈ J.attach) => hpt i)]
        exact Finset.sum_attach J (fun k => (if h : k ∈ J then g k else 0))
      have h3 : (∑ k ∈ J, (if h : k ∈ J then g k else 0))
          = ∑ k : Fin (df (m + 1)), (if h : k ∈ J then g k else 0) :=
        Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by rw [dif_neg hk])
      rw [h2, h3]
    have hsum3 : ∀ (F : Fin (df (m + 1)) → ℝ),
        ∑ k : Fin (df (m + 1)), F k
          = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ := by
      intro F
      have hne01 : (⟨0, by omega⟩ : Fin (df (m + 1))) ≠ ⟨1, by omega⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      have hne02 : (⟨0, by omega⟩ : Fin (df (m + 1))) ≠ ⟨2, by omega⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      have hne12 : (⟨1, by omega⟩ : Fin (df (m + 1))) ≠ ⟨2, by omega⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin (df (m + 1)))),
          k ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (df (m + 1)))) →
            F k = 0 := by
        intro k _ hk
        exfalso
        apply hk
        rcases htri k with h | h | h <;> rw [h] <;> simp
      have h1 : (∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} :
            Finset (Fin (df (m + 1)))), F k)
          = ∑ k : Fin (df (m + 1)), F k :=
        Finset.sum_subset (Finset.subset_univ _) hzero
      have h2 : (∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} :
            Finset (Fin (df (m + 1)))), F k)
          = F ⟨0, by omega⟩ + (F ⟨1, by omega⟩ + F ⟨2, by omega⟩) := by
        rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
      rw [← h1, h2]
      ring
    let u : Fin (df (m + 1)) → ℝ := fun k => if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0
    have hrowsum : ∀ (i : ↥I),
        (∑ j : ↥J, WtF (m + 1) ↑i ↑j * x.ofLp j)
          = ∑ k : Fin (df (m + 1)), WtF (m + 1) ↑i k * u k := by
      intro i
      have h1 : (∑ j : ↥J, WtF (m + 1) ↑i ↑j * x.ofLp j)
          = ∑ j : ↥J, WtF (m + 1) ↑i ↑j * u ↑j :=
        Finset.sum_congr rfl (fun j _ => by simp only [u, dif_pos j.2])
      rw [h1, hsum_ext (fun k => WtF (m + 1) ↑i k * u k)]
      exact Finset.sum_congr rfl (fun k _ => by
        by_cases hk : k ∈ J
        · rw [dif_pos hk]
        · have hz : u k = 0 := by simp only [u, dif_neg hk]
          rw [dif_neg hk, hz, mul_zero])
    have hunorm : ‖x‖ ^ 2 = ∑ k : Fin (df (m + 1)), (u k) ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ∑ j : ↥J, (x.ofLp j) ^ 2 := hxnormJ x
      rw [h1]
      have hstep : (∑ j : ↥J, (x.ofLp j) ^ 2) = ∑ j : ↥J, (u ↑j) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by simp only [u, dif_pos j.2])
      rw [hstep, hsum_ext (fun k => (u k) ^ 2)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k ∈ J
      · rw [dif_pos hk]
      · have hz : u k = 0 := by simp only [u, dif_neg hk]
        rw [dif_neg hk, hz]
        ring
    let Bm : Matrix ↥I ↥J ℝ := fun (i : ↥I) (j : ↥J) => Th.W (m + 1) ↑i ↑j
    let yv : EuclideanSpace ℝ ↥I := (Matrix.toEuclideanLin Bm) x
    change ‖yv‖ ≤ M * ‖x‖
    have hrow : ∀ i : ↥I, yv.ofLp i = ∑ j : ↥J, WtF (m + 1) ↑i ↑j * x.ofLp j := by
      intro i
      have h1 : yv.ofLp i = Bm.mulVec x.ofLp i := by
        simp only [yv, Matrix.ofLp_toEuclideanLin_apply]
      rw [h1, probeC Bm x.ofLp i]

    by_cases hlt : m + 1 < D
    · have hdf1 : df (m + 1 + 1) = 3 := by
        show (if m + 1 + 1 = 0 then 1 else if m + 1 + 1 = D + 1 then 1 else 3) = 3
        rw [if_neg (by omega), if_neg (by omega)]
      have hdfm : df (m + 1) = 3 := by
        show (if m + 1 = 0 then 1 else if m + 1 = D + 1 then 1 else 3) = 3
        rw [if_neg (by omega), if_neg (by omega)]
      have hfam1 : fam Th (m + 1 + 1) = admissibleIdx (WtF (m + 1)) (btF (m + 1)) := by
        rw [fam, dif_neg (by omega : ¬ (m + 1 + 1 = 0)),
          dif_neg (by omega : ¬ (m + 1 + 1 = D + 1))]
        rw [castA]
        all_goals rfl
      have hfamB : fam Th (m + 1) = admissibleIdx (WtF m) (btF m) := by
        rw [fam, dif_neg (by omega : ¬ (m + 1 = 0)),
          dif_neg (by omega : ¬ (m + 1 = D + 1))]
        rw [castB]
        all_goals rfl
      have hne0' : ¬ (m + 1 = 0) := by omega
      have hneD' : ¬ (m + 1 = D) := by omega
      have hIadm : I ∈ admissibleIdx (WtF (m + 1)) (btF (m + 1)) := by
        rw [hfam1] at hI
        exact hI
      have hJadm : J ∈ admissibleIdx (WtF m) (btF m) := by
        rw [hfamB] at hJ
        exact hJ
      have hrowInt : ∀ (i : Fin (df (m + 1 + 1))) (j : Fin (df (m + 1))),
          WtF (m + 1) i j
            = (if i.val = 0 then (if j.val = 0 then (-1 : ℝ) else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then af (m + 1) else if j.val = 1 then af (m + 1) else 1)) := by
        intro i j
        have hinner : WtF (m + 1) i j
            = (if m + 1 = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
               else if m + 1 = D then (if j.val = 0 then af D else if j.val = 1 then af D else 1)
               else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
                 else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
                 else (if j.val = 0 then af (m + 1) else if j.val = 1 then af (m + 1) else 1))) := rfl
        rw [hinner, if_neg (by omega : ¬ (m + 1 = 0)), if_neg (by omega : ¬ (m + 1 = D))]
      have htri : ∀ k : Fin (df (m + 1)),
          k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
        intro k
        have hk : k.val < 3 := by
          have h := k.isLt
          omega
        have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases hc with h | h | h
        · exact Or.inl (Fin.ext (by show k.val = 0; exact h))
        · exact Or.inr (Or.inl (Fin.ext (by show k.val = 1; exact h)))
        · exact Or.inr (Or.inr (Fin.ext (by show k.val = 2; exact h)))
      have hbiasInt : ∀ (i : Fin (df (m + 1 + 1))),
          btF (m + 1) i
            = (if i.val = 0 then af (m + 1) / 2
               else if i.val = 1 then -(af (m + 1) / 2) else - (af (m + 1)) ^ 2) := by
        intro i
        have hinner : btF (m + 1) i
            = (if m + 1 = 0 then
                (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
               else if m + 1 = D then - (af D) ^ 2
               else (if i.val = 0 then af (m + 1) / 2 else if i.val = 1 then -(af (m + 1) / 2)
                 else - (af (m + 1)) ^ 2)) := rfl
        rw [hinner, if_neg (by omega : ¬ (m + 1 = 0)), if_neg (by omega : ¬ (m + 1 = D))]
      have hdI0 : (0 : ℕ) < df (m + 1 + 1) := by rw [hdf1]; norm_num
      have hdI1 : (1 : ℕ) < df (m + 1 + 1) := by rw [hdf1]; norm_num
      have hpairI : (WtF (m + 1) ⟨0, by omega⟩, btF (m + 1) ⟨0, by omega⟩)
          = (-(WtF (m + 1) ⟨1, by omega⟩), -(btF (m + 1) ⟨1, by omega⟩)) := by
        apply Prod.ext
        · funext j
          show WtF (m + 1) ⟨0, by omega⟩ j = -(WtF (m + 1) ⟨1, by omega⟩ j)
          rw [hrowInt ⟨0, by omega⟩ j, hrowInt ⟨1, by omega⟩ j]
          rcases htri j with h | h | h <;> rw [h] <;> (simp; try ring)
        · rw [hbiasInt ⟨0, by omega⟩, hbiasInt ⟨1, by omega⟩]
          simp
          try ring
      have hI01 : ¬ ((⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) ∈ I ∧ ⟨1, hdI1⟩ ∈ I) := by
        rintro ⟨ha, hb⟩
        have hadm := hIadm
        rw [admissibleIdx, Finset.mem_filter] at hadm
        refine hadm.2 ⟨0, hdI0⟩ ha ⟨1, hdI1⟩ hb ?_ ?_
        · intro h
          exact absurd (congrArg Fin.val h) (by simp)
        · exact hpairI
      have hmD'' : ¬ (m = D) := by omega
      have hdJ0 : (0 : ℕ) < df (m + 1) := by rw [hdfm]; norm_num
      have hdJ1 : (1 : ℕ) < df (m + 1) := by rw [hdfm]; norm_num
      have hrowM : ∀ (i : Fin (df (m + 1))) (j : Fin (df m)),
          WtF m i j
            = (if m = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
               else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
                 else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
                 else (if j.val = 0 then af m else if j.val = 1 then af m else 1))) := by
        intro i j
        have hinner : WtF m i j
            = (if m = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
               else if m = D then (if j.val = 0 then af D else if j.val = 1 then af D else 1)
               else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
                 else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
                 else (if j.val = 0 then af m else if j.val = 1 then af m else 1))) := rfl
        rw [hinner, if_neg hmD'']
      have hbiasM : ∀ (i : Fin (df (m + 1))),
          btF m i
            = (if m = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
               else (if i.val = 0 then af m / 2 else if i.val = 1 then -(af m / 2)
                 else - (af m) ^ 2)) := by
        intro i
        have hinner : btF m i
            = (if m = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
               else if m = D then - (af D) ^ 2
               else (if i.val = 0 then af m / 2 else if i.val = 1 then -(af m / 2)
                 else - (af m) ^ 2)) := rfl
        rw [hinner, if_neg hmD'']
      have hJ01 : ¬ ((⟨0, hdJ0⟩ : Fin (df (m + 1))) ∈ J ∧ ⟨1, hdJ1⟩ ∈ J) := by
        rintro ⟨ha, hb⟩
        have hadm := hJadm
        rw [admissibleIdx, Finset.mem_filter] at hadm
        refine hadm.2 ⟨0, hdJ0⟩ ha ⟨1, hdJ1⟩ hb ?_ ?_
        · intro h
          exact absurd (congrArg Fin.val h) (by simp)
        · apply Prod.ext
          · funext j
            show WtF m ⟨0, hdJ0⟩ j = -(WtF m ⟨1, hdJ1⟩ j)
            rw [hrowM ⟨0, by omega⟩ j, hrowM ⟨1, by omega⟩ j]
            by_cases hm0 : m = 0
            · subst hm0
              simp
            · have hdfm' : df m = 3 := by
                show (if m = 0 then 1 else if m = D + 1 then 1 else 3) = 3
                rw [if_neg hm0, if_neg (by omega : ¬ (m = D + 1))]
              have htriM : ∀ k : Fin (df m),
                  k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
                intro k
                have hk : k.val < 3 := by
                  have h := k.isLt
                  omega
                have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
                rcases hc with h | h | h
                · exact Or.inl (Fin.ext (by show k.val = 0; exact h))
                · exact Or.inr (Or.inl (Fin.ext (by show k.val = 1; exact h)))
                · exact Or.inr (Or.inr (Fin.ext (by show k.val = 2; exact h)))
              rcases htriM j with h | h | h <;> rw [h] <;> (simp [hm0]; try ring)
          · rw [hbiasM ⟨0, by omega⟩, hbiasM ⟨1, by omega⟩]
            by_cases hm0 : m = 0
            · subst hm0
              simp
            · simp [hm0]
              try ring

      have hu01 : u ⟨0, by omega⟩ * u ⟨1, by omega⟩ = 0 := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (df (m + 1))) ∈ J
        · have h1 : (⟨1, by omega⟩ : Fin (df (m + 1))) ∉ J := fun h1 => hJ01 ⟨h0, h1⟩
          have hz : u ⟨1, by omega⟩ = 0 := by simp only [u, dif_neg h1]
          rw [hz, mul_zero]
        · have hz : u ⟨0, by omega⟩ = 0 := by simp only [u, dif_neg h0]
          rw [hz, zero_mul]
      have hdI2 : (2 : ℕ) < df (m + 1 + 1) := by rw [hdf1]; norm_num
      have hxnorm2 : ‖x‖ ^ 2
          = (u ⟨0, by omega⟩ + u ⟨1, by omega⟩) ^ 2 + (u ⟨2, by omega⟩) ^ 2 := by
        have h1 : ‖x‖ ^ 2 = ∑ k : Fin (df (m + 1)), (u k) ^ 2 := hunorm
        rw [h1, hsum3 (fun k => (u k) ^ 2)]
        have hsq : (u ⟨0, by omega⟩ + u ⟨1, by omega⟩) ^ 2
            = u ⟨0, by omega⟩ ^ 2 + 2 * (u ⟨0, by omega⟩ * u ⟨1, by omega⟩)
              + u ⟨1, by omega⟩ ^ 2 := by ring
        rw [hsq, hu01]
        ring
      let sc : ℝ := u ⟨0, by omega⟩ + u ⟨1, by omega⟩
      let wc : ℝ := u ⟨2, by omega⟩
      have hsc : sc = u ⟨0, by omega⟩ + u ⟨1, by omega⟩ := rfl
      have hwc : wc = u ⟨2, by omega⟩ := rfl
      have hxnorm2' : ‖x‖ ^ 2 = sc ^ 2 + wc ^ 2 := by
        rw [hxnorm2, hsc, hwc]
      let G : Fin (df (m + 1 + 1)) → ℝ :=
        fun k => (∑ j : Fin (df (m + 1)), WtF (m + 1) k j * u j) ^ 2
      have hyvnorm : ‖yv‖ ^ 2 = ∑ k ∈ I, G k := by
        rw [hxnormI yv, Finset.univ_eq_attach,
          Finset.sum_congr rfl (fun i (_ : i ∈ I.attach) => by
            show (yv.ofLp i) ^ 2 = G ↑i
            rw [hrow i, hrowsum i])]
        exact Finset.sum_attach I G
      have htriI : ∀ k : Fin (df (m + 1 + 1)),
          k = (⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) ∨ k = ⟨1, hdI1⟩ ∨ k = ⟨2, hdI2⟩ := by
        intro k
        have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by
          have h := k.isLt
          omega
        rcases hc with h | h | h
        · exact Or.inl (Fin.ext (by show k.val = 0; exact h))
        · exact Or.inr (Or.inl (Fin.ext (by show k.val = 1; exact h)))
        · exact Or.inr (Or.inr (Fin.ext (by show k.val = 2; exact h)))
      have hval0 : (∑ j : Fin (df (m + 1)),
            WtF (m + 1) (⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) j * u j) ^ 2 = sc ^ 2 := by
        rw [hsum3 (fun j => WtF (m + 1) (⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) j * u j),
          hrowInt ⟨0, hdI0⟩ ⟨0, by omega⟩, hrowInt ⟨0, hdI0⟩ ⟨1, by omega⟩,
          hrowInt ⟨0, hdI0⟩ ⟨2, by omega⟩, hsc]
        simp
        try ring
      have hval1 : (∑ j : Fin (df (m + 1)),
            WtF (m + 1) (⟨1, hdI1⟩ : Fin (df (m + 1 + 1))) j * u j) ^ 2 = sc ^ 2 := by
        rw [hsum3 (fun j => WtF (m + 1) (⟨1, hdI1⟩ : Fin (df (m + 1 + 1))) j * u j),
          hrowInt ⟨1, hdI1⟩ ⟨0, by omega⟩, hrowInt ⟨1, hdI1⟩ ⟨1, by omega⟩,
          hrowInt ⟨1, hdI1⟩ ⟨2, by omega⟩, hsc]
        simp
        try ring
      have hval2 : (∑ j : Fin (df (m + 1)),
            WtF (m + 1) (⟨2, hdI2⟩ : Fin (df (m + 1 + 1))) j * u j) ^ 2
          = (af (m + 1) * sc + wc) ^ 2 := by
        rw [hsum3 (fun j => WtF (m + 1) (⟨2, hdI2⟩ : Fin (df (m + 1 + 1))) j * u j),
          hrowInt ⟨2, hdI2⟩ ⟨0, by omega⟩, hrowInt ⟨2, hdI2⟩ ⟨1, by omega⟩,
          hrowInt ⟨2, hdI2⟩ ⟨2, by omega⟩, hsc, hwc]
        simp
        try ring
      have hne02 : (⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) ≠ ⟨2, hdI2⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      have hne12 : (⟨1, hdI1⟩ : Fin (df (m + 1 + 1))) ≠ ⟨2, hdI2⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      have hagg : (∑ k ∈ I, G k) ≤ sc ^ 2 + (af (m + 1) * sc + wc) ^ 2 := by
        by_cases h0 : (⟨0, hdI0⟩ : Fin (df (m + 1 + 1))) ∈ I
        · have hsub : I ⊆ ({⟨0, hdI0⟩, ⟨2, hdI2⟩} : Finset (Fin (df (m + 1 + 1)))) := by
            intro k hk
            rcases htriI k with h | h | h
            · rw [h]
              simp
            · rw [h] at hk
              exact absurd ⟨h0, hk⟩ hI01
            · rw [h]
              simp
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => sq_nonneg (∑ j : Fin (df (m + 1)), WtF (m + 1) k j * u j))
          rw [Finset.sum_pair hne02, hval0, hval2] at hle
          exact hle
        · have hsub : I ⊆ ({⟨1, hdI1⟩, ⟨2, hdI2⟩} : Finset (Fin (df (m + 1 + 1)))) := by
            intro k hk
            rcases htriI k with h | h | h
            · rw [h] at hk
              exact absurd hk h0
            · rw [h]
              simp
            · rw [h]
              simp
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => sq_nonneg (∑ j : Fin (df (m + 1)), WtF (m + 1) k j * u j))
          rw [Finset.sum_pair hne12, hval1, hval2] at hle
          exact hle
      have hnorm2 : ‖yv‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
        rw [hyvnorm]
        calc (∑ k ∈ I, G k) ≤ sc ^ 2 + (af (m + 1) * sc + wc) ^ 2 := hagg
          _ ≤ M ^ 2 * (sc ^ 2 + wc ^ 2) := hkey sc wc
          _ = M ^ 2 * ‖x‖ ^ 2 := by rw [hxnorm2']
      have hfin : ‖yv‖ * ‖yv‖ ≤ (M * ‖x‖) * (M * ‖x‖) := by
        calc ‖yv‖ * ‖yv‖ = ‖yv‖ ^ 2 := by ring
          _ ≤ M ^ 2 * ‖x‖ ^ 2 := hnorm2
          _ = (M * ‖x‖) * (M * ‖x‖) := by ring
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM0 (norm_nonneg x)) hfin
    · have hD1 : m + 1 + 1 = D + 1 := by omega
      have hfamD1 : fam Th (m + 1 + 1) = {Finset.univ} := by
        rw [fam, dif_neg (by omega : ¬ (m + 1 + 1 = 0)), dif_pos hD1]
      have hdfD : df (m + 1 + 1) = 1 := by
        show (if m + 1 + 1 = 0 then 1 else if m + 1 + 1 = D + 1 then 1 else 3) = 1
        rw [if_neg (by omega), if_pos hD1]
      have hIuniv : I = Finset.univ := by
        rw [hfamD1] at hI
        simpa using hI
      have hDm : m + 1 = D := by omega
      have hrowD : ∀ (i : Fin (df (m + 1 + 1))) (j : Fin (df (m + 1))),
          WtF (m + 1) i j
            = (if j.val = 0 then af (m + 1) else if j.val = 1 then af (m + 1) else 1) := by
        intro i j
        have hinner : WtF (m + 1) i j
            = (if m + 1 = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
               else if m + 1 = D then (if j.val = 0 then af D else if j.val = 1 then af D else 1)
               else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
                 else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
                 else (if j.val = 0 then af (m + 1) else if j.val = 1 then af (m + 1) else 1))) := rfl
        rw [hinner, if_neg (by omega : ¬ (m + 1 = 0)), if_pos hDm, ← hDm]
      have hdim1 : Th.dim (m + 1 + 1) = 1 := hdfD
      have hdi : (0 : ℕ) < Th.dim (m + 1 + 1) := by rw [hdim1]; norm_num
      let i₀ : ↥I := ⟨⟨0, hdi⟩, by rw [hIuniv]; exact Finset.mem_univ _⟩
      have huniq : (Finset.univ : Finset ↥I) = {i₀} := by
        ext i
        constructor
        · intro _
          rw [Finset.mem_singleton]
          exact Subtype.ext (Fin.ext (by
            have h1 := (i : Fin (Th.dim (m + 1 + 1))).isLt
            have h2 := ((i₀ : ↥I) : Fin (Th.dim (m + 1 + 1))).isLt
            omega))
        · intro _
          exact Finset.mem_univ i
      have hIpt : ∀ (g : ↥I → ℝ), (∑ i : ↥I, g i) = g i₀ := by
        intro g
        rw [huniq]
        exact Finset.sum_singleton g i₀
      have hnormyv : ‖yv‖ ^ 2 = (∑ k : Fin (df (m + 1)), WtF (m + 1) ↑i₀ k * u k) ^ 2 := by
        rw [hxnormI yv, hIpt (fun i => (yv.ofLp i) ^ 2), hrow i₀, hrowsum i₀]
      have hrownorm : (∑ k : Fin (df (m + 1)), (WtF (m + 1) ↑i₀ k) ^ 2)
          = 1 + 2 * (af (m + 1)) ^ 2 := by
        rw [hsum3 (fun k => (WtF (m + 1) ↑i₀ k) ^ 2),
          hrowD (↑i₀) ⟨0, by omega⟩, hrowD (↑i₀) ⟨1, by omega⟩,
          hrowD (↑i₀) ⟨2, by omega⟩]
        simp
        try ring
      have hrowbound : (∑ k : Fin (df (m + 1)), WtF (m + 1) ↑i₀ k * u k) ^ 2
          ≤ (1 + 2 * (af (m + 1)) ^ 2) * ‖x‖ ^ 2 := by
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
          (fun k : Fin (df (m + 1)) => WtF (m + 1) ↑i₀ k)
          (fun k : Fin (df (m + 1)) => u k)
        rw [← hunorm] at hcs2
        exact le_trans hcs2 (mul_le_mul_of_nonneg_right (le_of_eq hrownorm) (sq_nonneg ‖x‖))
      have hfin : ‖yv‖ * ‖yv‖ ≤ (M * ‖x‖) * (M * ‖x‖) := by
        have h1 : ‖yv‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 :=
          le_trans (le_of_eq hnormyv) (le_trans hrowbound
            (mul_le_mul_of_nonneg_right hMsq2 (sq_nonneg ‖x‖)))
        calc ‖yv‖ * ‖yv‖ = ‖yv‖ ^ 2 := by ring
          _ ≤ M ^ 2 * ‖x‖ ^ 2 := h1
          _ = (M * ‖x‖) * (M * ‖x‖) := by ring
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM0 (norm_nonneg x)) hfin
  · have hempty : ({x : ℝ | ∃ I ∈ fam Th (n + 1), ∃ J ∈ fam Th n, x = subOpNorm (Th.W n) I J} : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨I, hI, J, hJ, hx⟩
      exact hne ⟨x, I, hI, J, hJ, hx⟩
    rw [hempty, Real.sSup_empty]
    exact hMnn
  /- @proof-region region.target-node.session.2f4f1143c9c83351 end -/

end Statlib.Imported

