import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1292355002_04a03b6e_3f619276
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_410991815_4c0070dc_c63752ed
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_788868173_d3fce9fe_c0b1e79b

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3571109950_130d18c5 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (h : Fin d → ℝ) (hh_pos : ∀ k : Fin d, 0 < h k) (hh_le_one : ∀ k : Fin d, h k ≤ 1)
    (w : Fin d → ℕ) (T : Finset (Fin d)) (ell : Fin d) (q : ℝ)
    (hell : ell ∉ T) (hq0 : 0 < q) (hq2 : q < 2)
    (hbudget : ((∑ j : Fin d, w j) : ℝ) + 2 * (T.card : ℝ) + q < s)
    (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hadm : ∀ k ∈ insert ell T, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2),
    |∑ nu ∈ (Finset.univ.filter
          (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert ell T → nu j = DiffSign.zero)),
        (∏ k : Fin d, if k ∈ insert ell T then DiffSign.weight (nu k) else (1 : ℝ)) *
          partialDeriv w f (fun k : Fin d => y k + (match nu k with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
      ≤ ((1 / 8 : ℝ) ^ T.card) * (h ell / 2) ^ q * ∏ k ∈ T, (h k) ^ 2 := by
  /- @proof-region region.target-node.session.4078dcfaff8b64c6 begin -/
  classical
  intro d hd s hs f hf h hh_pos hh_le_one w T ell q hell hq0 hq2 hbudget y hy hadm
  have key : ∀ (T : Finset (Fin d)) (w : Fin d → ℕ) (q : ℝ) (y : Fin d → ℝ),
      ell ∉ T →
      0 < q → q < 2 →
      ((∑ j : Fin d, w j) : ℝ) + 2 * (T.card : ℝ) + q < s →
      y ∈ unitCube d →
      (∀ k ∈ insert ell T, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2) →
      |∑ nu ∈ (Finset.univ.filter
            (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert ell T → nu j = DiffSign.zero)),
          (∏ k : Fin d, if k ∈ insert ell T then DiffSign.weight (nu k) else (1 : ℝ)) *
            partialDeriv w f (fun k : Fin d => y k + (match nu k with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
        ≤ ((1 / 8 : ℝ) ^ T.card) * (h ell / 2) ^ q * ∏ k ∈ T, (h k) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro w q y hell hq0 hq2 hbudget hy hadm
      have hR : ((1 / 8 : ℝ) ^ (∅ : Finset (Fin d)).card) * (h ell / 2) ^ q *
          ∏ k ∈ (∅ : Finset (Fin d)), (h k) ^ 2 = (h ell / 2) ^ q := by
        simp
      set e : DiffSign → (Fin d → DiffSign) := fun σ j => if j = ell then σ else DiffSign.zero with he
      have hfib : (Finset.univ.filter (fun nu : Fin d → DiffSign =>
            ∀ j : Fin d, j ∉ insert ell (∅ : Finset (Fin d)) → nu j = DiffSign.zero))
          = (Finset.univ : Finset DiffSign).image e := by
        ext nu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hnu
          refine ⟨nu ell, ?_⟩
          funext j
          by_cases hj : j = ell
          · simp [he, hj]
          · have h0 : nu j = DiffSign.zero := hnu j (by simp [hj])
            simp [he, hj, h0]
        · rintro ⟨σ, rfl⟩
          intro j hj
          have hje : j ≠ ell := by
            intro h
            exact hj (by simp [h])
          simp [he, hje]
      have hinj : Set.InjOn e ((Finset.univ : Finset DiffSign) : Set DiffSign) := by
        intro σ _ τ _ hστ
        have h := congrFun hστ ell
        simpa [he] using h
      have h3 : ∀ G : DiffSign → ℝ,
          (∑ σ : DiffSign, G σ) = G DiffSign.neg + (G DiffSign.zero + G DiffSign.pos) := by
        intro G
        have hu : (Finset.univ : Finset DiffSign) = {DiffSign.neg, DiffSign.zero, DiffSign.pos} := by
          ext x
          cases x <;> simp
        rw [hu]
        simp [Finset.sum_insert]
      have hprod : ∀ σ : DiffSign,
          (∏ k : Fin d, if k ∈ insert ell (∅ : Finset (Fin d)) then DiffSign.weight (e σ k) else (1 : ℝ))
            = DiffSign.weight σ := by
        intro σ
        have h1 : (∏ k : Fin d,
              if k ∈ insert ell (∅ : Finset (Fin d)) then DiffSign.weight (e σ k) else (1 : ℝ))
            = ∏ k ∈ ({ell} : Finset (Fin d)),
              (if k ∈ insert ell (∅ : Finset (Fin d)) then DiffSign.weight (e σ k) else (1 : ℝ)) := by
          refine (Finset.prod_subset ?_ ?_).symm
          · intro x _; simp
          · intro x _ hx
            simp only [Finset.mem_singleton] at hx
            simp [hx]
        rw [h1, Finset.prod_singleton]
        simp [he]
      rw [hR, hfib, Finset.sum_image hinj, h3]
      simp only [hprod]
      have hptneg : (fun k : Fin d => y k + (match e DiffSign.neg k with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h k / 2))
          = (fun j : Fin d => if j = ell then y j - (h ell / 2) else y j) := by
        funext j
        by_cases hj : j = ell <;> simp [he, hj, sub_eq_add_neg]
      have hptzero : (fun k : Fin d => y k + (match e DiffSign.zero k with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h k / 2)) = y := by
        funext j
        by_cases hj : j = ell <;> simp [he, hj, sub_eq_add_neg]
      have hptpos : (fun k : Fin d => y k + (match e DiffSign.pos k with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h k / 2))
          = (fun j : Fin d => if j = ell then y j + (h ell / 2) else y j) := by
        funext j
        by_cases hj : j = ell <;> simp [he, hj, sub_eq_add_neg]
      have hmemE : ell ∈ insert ell (∅ : Finset (Fin d)) := by simp
      have ht : |h ell / 2| ≤ 1 := by
        rw [abs_of_pos (by linarith [hh_pos ell])]
        linarith [hh_le_one ell]
      have hy_neg : (fun j : Fin d => if j = ell then y j - (h ell / 2) else y j) ∈ unitCube d := by
        intro j
        show (if j = ell then y j - (h ell / 2) else y j) ∈ Set.Icc (0 : ℝ) 1
        by_cases hj : j = ell
        · rw [if_pos hj, hj]
          exact ⟨by linarith [(hadm ell hmemE).1], by linarith [(hadm ell hmemE).2, hh_pos ell]⟩
        · rw [if_neg hj]
          exact hy j
      have hy_pos : (fun j : Fin d => if j = ell then y j + (h ell / 2) else y j) ∈ unitCube d := by
        intro j
        show (if j = ell then y j + (h ell / 2) else y j) ∈ Set.Icc (0 : ℝ) 1
        by_cases hj : j = ell
        · rw [if_pos hj, hj]
          exact ⟨by linarith [(hadm ell hmemE).1, hh_pos ell], by linarith [(hadm ell hmemE).2]⟩
        · rw [if_neg hj]
          exact hy j
      have hq_s : ((∑ j : Fin d, w j : ℕ) : ℝ) + q < s := by
        have hb : (∑ j : Fin d, ((w j : ℕ) : ℝ)) + q < s := by
          simpa using hbudget
        have hcast : ((∑ j : Fin d, w j : ℕ) : ℝ) = (∑ j : Fin d, ((w j : ℕ) : ℝ)) := by
          rw [Nat.cast_sum]
        linarith
      have hst := statopia_math_node_1292355002_04a03b6e d hd s hs f hf w q hq0 hq2 hq_s
        ell (h ell / 2) ht y hy hy_neg hy_pos
      rw [hptneg, hptzero, hptpos]
      have wneg : DiffSign.weight DiffSign.neg = (-(1 / 2) : ℝ) := rfl
      have wzero : DiffSign.weight DiffSign.zero = (1 : ℝ) := rfl
      have wpos : DiffSign.weight DiffSign.pos = (-(1 / 2) : ℝ) := rfl
      rw [wneg, wzero, wpos]
      have htq : |h ell / 2| ^ q = (h ell / 2) ^ q := by
        rw [abs_of_pos (by linarith [hh_pos ell])]
      rw [← htq]
      refine le_trans (le_of_eq ?_) hst
      congr 1
      ring
    | insert k T' hk ih =>
      intro w q y hell hq0 hq2 hbudget hy hadm
      set U : Finset (Fin d) := insert ell T' with hU
      have hellU : ell ∉ T' := fun h => hell (Finset.mem_insert_of_mem h)
      have hkU : k ∉ U := by
        rw [hU]
        intro h
        simp only [Finset.mem_insert] at h
        rcases h with h | h
        · exact hell (by simp [h])
        · exact hk h
      rw [Finset.insert_comm ell k T', ← hU] at hadm ⊢
      set K : ℝ := ((1 / 8 : ℝ) ^ T'.card) * (h ell / 2) ^ q * ∏ j ∈ T', (h j) ^ 2 with hKdef
      have hbud : ((∑ j : Fin d, w j : ℕ) : ℝ) + 2 < s := by
        have hb : (∑ j : Fin d, ((w j : ℕ) : ℝ)) + 2 * ((insert k T').card : ℝ) + q < s := by
          simpa using hbudget
        have h1 : (1 : ℕ) ≤ (insert k T').card := by
          have hsub : ({k} : Finset (Fin d)) ⊆ insert k T' := by
            intro x hx
            simp only [Finset.mem_singleton] at hx
            rw [hx]
            exact Finset.mem_insert_self k T'
          have hc := Finset.card_le_card hsub
          simpa using hc
        have hle : (1 : ℝ) ≤ ((insert k T').card : ℝ) := by exact_mod_cast h1
        have hcast : ((∑ j : Fin d, w j : ℕ) : ℝ) = (∑ j : Fin d, ((w j : ℕ) : ℝ)) := by
          rw [Nat.cast_sum]
        rw [hcast]
        linarith
      set Ψ : ℝ → ℝ := fun t =>
          ∑ mu ∈ (Finset.univ.filter
                (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
            (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
              partialDeriv w f
                (fun j : Fin d => (if j = k then y j + t else y j) +
                  (match mu j with
                    | DiffSign.neg => (-1 : ℝ)
                    | DiffSign.zero => (0 : ℝ)
                    | DiffSign.pos => (1 : ℝ)) * (h j / 2)) with hΨ
      have hKbound : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
          |∑ mu ∈ (Finset.univ.filter
                (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
              (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
                partialDeriv (Function.update w k (w k + 2)) f
                  (fun j : Fin d => (if j = k then y j + t else y j) +
                    (match mu j with
                      | DiffSign.neg => (-1 : ℝ)
                      | DiffSign.zero => (0 : ℝ)
                      | DiffSign.pos => (1 : ℝ)) * (h j / 2))| ≤ K := by
        intro t ht
        have hsingle : (∑ j : Fin d, (if j = k then (2 : ℝ) else 0)) = 2 := by
          have hsub : ({k} : Finset (Fin d)) ⊆ Finset.univ := by
            intro x _
            simp
          have hpoint : ∀ x ∈ (Finset.univ : Finset (Fin d)), x ∉ ({k} : Finset (Fin d)) →
              (if x = k then (2 : ℝ) else 0) = 0 := by
            intro x _ hx
            simp only [Finset.mem_singleton] at hx
            simp [hx]
          have h := (Finset.sum_subset hsub hpoint).symm
          rw [h, Finset.sum_singleton]
          simp
        have hupd : ∀ j : Fin d,
            Function.update w k (w k + 2) j = w j + (if j = k then 2 else 0) := by
          intro j
          by_cases hj : j = k
          · simp [Function.update, hj]
          · simp [Function.update, hj]
        have hcast : (∑ j : Fin d, ((Function.update w k (w k + 2) j : ℕ) : ℝ))
            = (∑ j : Fin d, ((w j : ℕ) : ℝ)) + 2 := by
          have hpt : ∀ j : Fin d,
              ((Function.update w k (w k + 2) j : ℕ) : ℝ) =
                (w j : ℝ) + (if j = k then (2 : ℝ) else 0) := by
            intro j
            rw [hupd j]
            by_cases hj : j = k
            · rw [if_pos hj, if_pos hj]; simp
            · rw [if_neg hj, if_neg hj]; simp
          calc (∑ j : Fin d, ((Function.update w k (w k + 2) j : ℕ) : ℝ))
              = ∑ j : Fin d, ((w j : ℝ) + (if j = k then (2 : ℝ) else 0)) :=
                Finset.sum_congr rfl (fun j _ => hpt j)
            _ = (∑ j : Fin d, (w j : ℝ)) + ∑ j : Fin d, (if j = k then (2 : ℝ) else 0) :=
                Finset.sum_add_distrib
            _ = (∑ j : Fin d, (w j : ℝ)) + 2 := by rw [hsingle]
        have hbud' : (∑ j : Fin d, ((Function.update w k (w k + 2) j : ℕ) : ℝ))
            + 2 * (T'.card : ℝ) + q < s := by
          have hb0 : (∑ j : Fin d, ((w j : ℕ) : ℝ)) + 2 * (((insert k T').card : ℕ) : ℝ) + q < s := by
            simpa using hbudget
          rw [Finset.card_insert_of_notMem hk] at hb0
          push_cast at hb0
          rw [hcast]
          linarith
        have hzmem : (fun j : Fin d => if j = k then y j + t else y j) ∈ unitCube d := by
          intro j
          show (if j = k then y j + t else y j) ∈ Set.Icc (0 : ℝ) 1
          by_cases hj : j = k
          · rw [if_pos hj, hj]
            have hkk := hadm k (Finset.mem_insert_self k U)
            exact ⟨by linarith [hkk.1, ht.1], by linarith [hkk.2, ht.2]⟩
          · rw [if_neg hj]
            by_cases hju : j ∈ insert k U
            · have hjj := hadm j hju
              exact ⟨by linarith [hjj.1, hh_pos j], by linarith [hjj.2, hh_pos j]⟩
            · exact hy j
        have hzmarg : ∀ j ∈ insert ell T',
            h j / 2 ≤ (fun j : Fin d => if j = k then y j + t else y j) j ∧
              (fun j : Fin d => if j = k then y j + t else y j) j ≤ 1 - h j / 2 := by
          intro j hj
          have hkU' : k ∉ insert ell T' := by
            rw [← hU]
            exact hkU
          have hjk : j ≠ k := by
            intro h
            exact hkU' (h ▸ hj)
          show h j / 2 ≤ (if j = k then y j + t else y j) ∧
            (if j = k then y j + t else y j) ≤ 1 - h j / 2
          rw [if_neg hjk]
          have hjU : j ∈ U := by
            rw [← hU] at hj
            exact hj
          exact hadm j (Finset.mem_insert_of_mem hjU)
        simpa [hU, hKdef] using
          ih (Function.update w k (w k + 2)) q (fun j : Fin d => if j = k then y j + t else y j)
            hellU hq0 hq2 hbud' hzmem hzmarg
      have ha : (0 : ℝ) ≤ h k / 2 := by linarith [hh_pos k]
      have hKnn : (0 : ℝ) ≤ K := by
        rw [hKdef]
        refine mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (by linarith [hh_pos ell]) q)) ?_
        exact Finset.prod_nonneg (fun j _ => sq_nonneg (h j))
      obtain ⟨hcont, hdiff, hdiff2, hbound⟩ :=
        statopia_math_node_410991815_4c0070dc d hd s hs f hf h hh_pos hh_le_one
          w U k hkU K hbud y hy hadm hKbound
      have hcont' : ContinuousOn Ψ (Set.Icc (-(h k / 2)) (h k / 2)) := by
        rw [hΨ]; exact hcont
      have hdiff' : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ Ψ t := by
        intro t ht; rw [hΨ]; exact hdiff t ht
      have hdiff2' : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ (deriv Ψ) t := by
        intro t ht; rw [hΨ]; exact hdiff2 t ht
      have hbound' : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), |deriv (deriv Ψ) t| ≤ K := by
        intro t ht; rw [hΨ]; exact hbound t ht
      have hst2 : |Ψ 0 - (1 / 2) * Ψ (-(h k / 2)) - (1 / 2) * Ψ (h k / 2)|
          ≤ K * (h k / 2) ^ 2 / 2 := by
        exact (statopia_math_node_788868173_d3fce9fe Ψ (h k / 2) K ha hKnn hcont' hdiff' hdiff2'
          hbound').2
      have hreq : K * (h k / 2) ^ 2 / 2
          = ((1 / 8 : ℝ) ^ (insert k T').card) * (h ell / 2) ^ q *
            ∏ j ∈ insert k T', (h j) ^ 2 := by
        rw [hKdef, Finset.card_insert_of_notMem hk, Finset.prod_insert hk, pow_succ]
        ring
      have hsplit : (∑ nu ∈ (Finset.univ.filter
            (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert k U → nu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ insert k U then DiffSign.weight (nu j) else (1 : ℝ)) *
            partialDeriv w f (fun j : Fin d => y j + (match nu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
          = DiffSign.weight DiffSign.neg * Ψ (-(h k / 2)) +
            (DiffSign.weight DiffSign.zero * Ψ 0 + DiffSign.weight DiffSign.pos * Ψ (h k / 2)) := by
        set F : (Fin d → DiffSign) → ℝ := fun nu =>
          (∏ j : Fin d, if j ∈ insert k U then DiffSign.weight (nu j) else (1 : ℝ)) *
            partialDeriv w f (fun j : Fin d => y j + (match nu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)) with hF
        set SU : Finset (Fin d → DiffSign) :=
          (Finset.univ.filter (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero))
          with hSU
        have hPsi : ∀ (t : ℝ), Ψ t =
            ∑ mu ∈ (Finset.univ.filter
                  (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
              (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
                partialDeriv w f
                  (fun j : Fin d => (if j = k then y j + t else y j) +
                    (match mu j with
                      | DiffSign.neg => (-1 : ℝ)
                      | DiffSign.zero => (0 : ℝ)
                      | DiffSign.pos => (1 : ℝ)) * (h j / 2)) := by
          intro t
          rw [hΨ]
        have h3 : ∀ H : DiffSign → ℝ,
            (∑ σ : DiffSign, H σ) = H DiffSign.neg + (H DiffSign.zero + H DiffSign.pos) := by
          intro H
          have hu : (Finset.univ : Finset DiffSign) = {DiffSign.neg, DiffSign.zero, DiffSign.pos} := by
            ext x
            cases x <;> simp
          rw [hu]
          simp [Finset.sum_insert]
        have hprod : ∀ (σ : DiffSign) (mu : Fin d → DiffSign),
            (∏ j : Fin d, if j ∈ insert k U then DiffSign.weight (Function.update mu k σ j) else (1 : ℝ))
              = DiffSign.weight σ * ∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ) := by
          intro σ mu
          have h1 : (∏ j : Fin d,
                if j ∈ insert k U then DiffSign.weight (Function.update mu k σ j) else (1 : ℝ))
              = ∏ j ∈ insert k U,
                  (if j ∈ insert k U then DiffSign.weight (Function.update mu k σ j) else (1 : ℝ)) := by
            refine (Finset.prod_subset ?_ ?_).symm
            · intro x _; simp
            · intro x _ hx
              simp [hx]
          rw [h1, Finset.prod_insert hkU]
          have hkfac : (if k ∈ insert k U then DiffSign.weight (Function.update mu k σ k) else (1 : ℝ))
              = DiffSign.weight σ := by
            rw [if_pos (Finset.mem_insert_self k U),
              show Function.update mu k σ k = σ from by simp [Function.update]]
          rw [hkfac]
          have hUfac : (∏ j ∈ U,
                (if j ∈ insert k U then DiffSign.weight (Function.update mu k σ j) else (1 : ℝ)))
              = ∏ j ∈ U, (if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) := by
            refine Finset.prod_congr rfl ?_
            intro j hj
            have hjk : j ≠ k := fun h => hkU (h ▸ hj)
            rw [if_pos (Finset.mem_insert_of_mem hj), if_pos hj,
              show Function.update mu k σ j = mu j from by simp [Function.update, hjk]]
          rw [hUfac]
          have h2 : (∏ j ∈ U, (if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)))
              = ∏ j : Fin d, (if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) := by
            refine Finset.prod_subset ?_ ?_
            · intro x _; exact Finset.mem_univ x
            · intro x _ hx; rw [if_neg hx]
          rw [h2]
        have hpoint : ∀ (σ : DiffSign) (t : ℝ),
            t = (match σ with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2) →
            ∀ mu : Fin d → DiffSign, mu k = DiffSign.zero →
            (fun j : Fin d => y j + (match Function.update mu k σ j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2))
              = (fun j : Fin d => (if j = k then y j + t else y j) +
                  (match mu j with
                    | DiffSign.neg => (-1 : ℝ)
                    | DiffSign.zero => (0 : ℝ)
                    | DiffSign.pos => (1 : ℝ)) * (h j / 2)) := by
          intro σ t ht mu hmuk
          funext j
          by_cases hj : j = k
          · rw [hj, if_pos rfl, hmuk,
              show Function.update mu k σ k = σ from by simp [Function.update]]
            simp [ht]
          · rw [if_neg hj,
              show Function.update mu k σ j = mu j from by simp [Function.update, hj]]
        have hfib : (Finset.univ.filter
              (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert k U → nu j = DiffSign.zero))
            = (Finset.univ ×ˢ SU).image
              (fun p : DiffSign × (Fin d → DiffSign) => Function.update p.2 k p.1) := by
          ext nu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_product]
          constructor
          · intro hnu
            refine ⟨(nu k, Function.update nu k DiffSign.zero), ?_, ?_⟩
            · rw [hSU]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro j hj
              by_cases hjk : j = k
              · rw [hjk]
                simp [Function.update]
              · rw [show Function.update nu k DiffSign.zero j = nu j from by simp [Function.update, hjk]]
                exact hnu j (by
                  rw [Finset.mem_insert]
                  rintro (h | h)
                  · exact hjk h
                  · exact hj h)
            · funext j
              by_cases hj : j = k <;> simp [Function.update, hj]
          · rintro ⟨p, hp, rfl⟩
            intro j hj
            rw [hSU] at hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hjk : j ≠ k := by
              intro h
              exact hj (by rw [Finset.mem_insert]; exact Or.inl h)
            rw [show Function.update p.2 k p.1 j = p.2 j from by simp [Function.update, hjk]]
            exact hp j (fun hU => hj (Finset.mem_insert_of_mem hU))
        have hinj : Set.InjOn (fun p : DiffSign × (Fin d → DiffSign) => Function.update p.2 k p.1)
            ((Finset.univ ×ˢ SU : Finset (DiffSign × (Fin d → DiffSign))) :
              Set (DiffSign × (Fin d → DiffSign))) := by
          rintro ⟨σ1, mu1⟩ h1 ⟨σ2, mu2⟩ h2 heq
          simp only [] at heq
          have h1' : (σ1, mu1) ∈ Finset.univ ×ˢ SU := h1
          have h2' : (σ2, mu2) ∈ Finset.univ ×ˢ SU := h2
          simp only [Finset.mem_product, Finset.mem_univ, true_and] at h1' h2'
          rw [hSU] at h1' h2'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
          have hz1 : mu1 k = DiffSign.zero := h1' k hkU
          have hz2 : mu2 k = DiffSign.zero := h2' k hkU
          have hσ : σ1 = σ2 := by
            have hh := congrFun heq k
            rw [show Function.update mu1 k σ1 k = σ1 from by simp [Function.update],
              show Function.update mu2 k σ2 k = σ2 from by simp [Function.update]] at hh
            exact hh
          have hmu : mu1 = mu2 := by
            funext j
            by_cases hj : j = k
            · rw [hj, hz1, hz2]
            · have hh := congrFun heq j
              rw [show Function.update mu1 k σ1 j = mu1 j from by simp [Function.update, hj],
                show Function.update mu2 k σ2 j = mu2 j from by simp [Function.update, hj]] at hh
              exact hh
          exact Prod.ext hσ hmu
        have hdecomp : (∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ insert k U → nu j = DiffSign.zero)), F nu)
            = ∑ σ : DiffSign, ∑ mu ∈ SU, F (Function.update mu k σ) := by
          rw [hfib, Finset.sum_image hinj,
            Finset.sum_product (s := (Finset.univ : Finset DiffSign)) (t := SU)
              (f := fun x : DiffSign × (Fin d → DiffSign) => F (Function.update x.2 k x.1))]
        have hterm : ∀ (σ : DiffSign) (t : ℝ),
            t = (match σ with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2) →
            (∑ mu ∈ SU, F (Function.update mu k σ)) = DiffSign.weight σ * Ψ t := by
          intro σ t ht
          rw [hPsi t, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro mu hmu
          have hmuk : mu k = DiffSign.zero := by
            simp only [hSU, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
            exact hmu k hkU
          simp only [hF]
          rw [hprod σ mu, hpoint σ t ht mu hmuk]
          ring
        rw [hdecomp, h3 (fun σ => ∑ mu ∈ SU, F (Function.update mu k σ)),
          hterm DiffSign.neg (-(h k / 2)) (by simp),
          hterm DiffSign.zero 0 (by simp),
          hterm DiffSign.pos (h k / 2) (by simp)]
      rw [← hreq, hsplit]
      refine le_trans (le_of_eq ?_) hst2
      have wneg : DiffSign.weight DiffSign.neg = (-(1 / 2) : ℝ) := rfl
      have wzero : DiffSign.weight DiffSign.zero = (1 : ℝ) := rfl
      have wpos : DiffSign.weight DiffSign.pos = (-(1 / 2) : ℝ) := rfl
      rw [wneg, wzero, wpos]
      congr 1
      ring
  exact key T w q y hell hq0 hq2 hbudget hy hadm
  /- @proof-region region.target-node.session.4078dcfaff8b64c6 end -/

end
end Statlib.Imported

