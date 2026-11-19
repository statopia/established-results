import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1292355002_04a03b6e_3f619276
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2008946365_d5697da8_cf2e0f28
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2375902559_1979b8df_f2bb97a4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3571109950_130d18c5_2da7cead
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3655743918_86fb9717_9c3358a6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_755451564_d02c5d98_3756cf36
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
theorem statopia_math_node_1176363309_568cc16d : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (h : Fin d → ℝ) (hh_pos : ∀ k : Fin d, 0 < h k) (hh_le_one : ∀ k : Fin d, h k ≤ 1)
    (x0 : Fin d → ℝ) (hx0_lower : ∀ k : Fin d, h k / 2 ≤ x0 k)
    (hx0_upper : ∀ k : Fin d, x0 k ≤ 1 - h k / 2)
    (S : Finset (Fin d)) (kappa : Fin d → ℝ)
    (hkappa_nonneg : ∀ k ∈ S, 0 ≤ kappa k) (hkappa_le_two : ∀ k ∈ S, kappa k ≤ 2)
    (hkappa_sum : (∑ k ∈ S, kappa k) ≤ s),
    |∑ nu ∈ (Finset.univ.filter
          (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ S → nu j = DiffSign.zero)),
        (∏ k : Fin d, if k ∈ S then DiffSign.weight (nu k) else (1 : ℝ)) *
          f (fun k : Fin d => x0 k + (match nu k with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
      ≤ (2 : ℝ) ^ S.card * ∏ k ∈ S, (h k) ^ (kappa k) := by
  /- @proof-region region.target-node.session.ef03c3886f2c0ffc begin -/
  intro d hd s hs f hf h hh_pos hh_le_one x0 hx0_lower hx0_upper S kappa
    hkappa_nonneg hkappa_le_two hkappa_sum
  obtain ⟨hP1, hP2, hP3⟩ := hf
  have hfB : InHolderBall d s f := ⟨hP1, hP2, hP3⟩
  have hpt : ∀ (w : Fin d → ℕ), (∑ k, w k) ≤ holderOrder s → ∀ x : Fin d → ℝ,
      x ∈ unitCube d → |partialDeriv w f x| ≤ 1 := by
    intro w hw x hx
    have h1 : cubeSup d (partialDeriv w f) ≤ (1 : ENNReal) := hP2 w hw
    have h2 : ENNReal.ofReal |partialDeriv w f x| ≤ (1 : ENNReal) :=
      le_trans (le_iSup (fun y : ↥(unitCube d) => ENNReal.ofReal |partialDeriv w f y|) ⟨x, hx⟩) h1
    have h4 : (ENNReal.ofReal |partialDeriv w f x|).toReal ≤ ((1 : ENNReal)).toReal :=
      ENNReal.toReal_mono (by simp) h2
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h4
  have hx0cube : x0 ∈ unitCube d := by
    intro k
    exact ⟨by linarith [hh_pos k, hx0_lower k], by linarith [hh_pos k, hx0_upper k]⟩
  let eps : DiffSign → ℝ := fun t => match t with
    | DiffSign.neg => (-1 : ℝ)
    | DiffSign.zero => (0 : ℝ)
    | DiffSign.pos => (1 : ℝ)
  have eps_cases : ∀ t : DiffSign, eps t = -1 ∨ eps t = 0 ∨ eps t = 1 := by
    intro t
    cases t
    · exact Or.inl (by simp [eps])
    · exact Or.inr (Or.inl (by simp [eps]))
    · exact Or.inr (Or.inr (by simp [eps]))
  have hdirList_zero : dirList (fun _ : Fin d => (0 : ℕ)) = [] := by
    simp [dirList]
  have hpd_zero : partialDeriv (fun _ : Fin d => (0 : ℕ)) f = f := by
    simp [partialDeriv, hdirList_zero]
  have hf_bound : ∀ x : Fin d → ℝ, x ∈ unitCube d → |f x| ≤ 1 := by
    intro x hx
    have h0 := hpt (fun _ : Fin d => (0 : ℕ)) (by simp) x hx
    simpa [hpd_zero] using h0
  have hprod_mem : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ),
      (∏ k : Fin d, if k ∈ T then g k else (1 : ℝ)) = ∏ k ∈ T, g k := by
    intro T g
    have h1 : (Finset.univ.filter (fun k : Fin d => k ∈ T)) = T := by
      ext k
      simp
    rw [← h1, Finset.prod_filter]
    simp
  have hprod_insert : ∀ (T : Finset (Fin d)) (a : Fin d), a ∉ T → ∀ g : Fin d → ℝ,
      (∏ k : Fin d, if k ∈ insert a T then g k else (1 : ℝ))
        = g a * ∏ k : Fin d, if k ∈ T then g k else (1 : ℝ) := by
    intro T a ha g
    rw [hprod_mem (insert a T) g, hprod_mem T g, Finset.prod_insert ha]
  have habsW : ∀ (T : Finset (Fin d)),
      (∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
          ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)),
        (∏ k : Fin d, if k ∈ T then |DiffSign.weight (nu k)| else (1 : ℝ)))
        = (2 : ℝ) ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        have hset : (Finset.univ.filter (fun nu : Fin d → DiffSign =>
            ∀ j : Fin d, j ∉ (∅ : Finset (Fin d)) → nu j = DiffSign.zero)) =
            ({fun _ => DiffSign.zero} : Finset (Fin d → DiffSign)) := by
          ext nu
          constructor
          · intro hnu
            have h' : nu = fun _ : Fin d => DiffSign.zero := by
              funext j
              exact (Finset.mem_filter.mp hnu).2 j (by simp)
            rw [h']
            simp
          · intro hnu
            simp only [Finset.mem_singleton] at hnu
            rw [hnu]
            simp
        rw [hset]
        simp
    | insert a T ha ih =>
        have hU : (Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ insert a T → nu j = DiffSign.zero)) =
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.neg else nu' k)) ∪
            (((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.zero else nu' k)) ∪
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.pos else nu' k))) := by
          ext nu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · intro hnu
            have key : ∀ j : Fin d, j ∉ T →
                (fun k : Fin d => if k = a then DiffSign.zero else nu k) j = DiffSign.zero := by
              intro j hj
              by_cases hja : j = a
              · simp [hja]
              · simp only [hja, if_false]
                exact hnu j (by
                  simp only [Finset.mem_insert, not_or]
                  exact ⟨hja, hj⟩)
            cases hsa : nu a
            · exact Or.inl ⟨_, key, by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩
            · exact Or.inr (Or.inl ⟨_, key,
                by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩)
            · exact Or.inr (Or.inr ⟨_, key,
                by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩)
          · rintro (⟨nu', hn', hEq⟩ | ⟨nu', hn', hEq⟩ | ⟨nu', hn', hEq⟩)
            all_goals
              intro j hj
              have hja : j ≠ a := by
                intro h
                exact hj (by simp [h])
              have hjJ : j ∉ T := by
                intro h
                exact hj (Finset.mem_insert_of_mem h)
              rw [← hEq]
              simp only [hja, if_false]
              exact hn' j hjJ
        have hdisjA : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.neg else nu' k))
            (((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.zero else nu' k)) ∪
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.pos else nu' k))) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rw [Finset.mem_image] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz'
          have hza : (fun k : Fin d => if k = a then DiffSign.neg else x k) a = DiffSign.neg := by
            simp
          rcases hz' with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
          · rw [← hyz] at hza
            simp at hza
          · rw [← hyz] at hza
            simp at hza
        have hdisjB : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.zero else nu' k))
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.pos else nu' k)) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rw [Finset.mem_image] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          rw [Finset.mem_image] at hz'
          have hza : (fun k : Fin d => if k = a then DiffSign.zero else x k) a = DiffSign.zero := by
            simp
          obtain ⟨y, hy, hyz⟩ := hz'
          rw [← hyz] at hza
          simp at hza
        have hfi : ∀ s : DiffSign,
            (∑ nu ∈ ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)).image
                  (fun nu' k => if k = a then s else nu' k)),
              (∏ k : Fin d, if k ∈ insert a T then |DiffSign.weight (nu k)| else (1 : ℝ)))
            = |DiffSign.weight s| *
              (∑ nu' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)),
              (∏ k : Fin d, if k ∈ T then |DiffSign.weight (nu' k)| else (1 : ℝ))) := by
          intro s
          have hinj : ∀ x ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)),
              ∀ y' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ T → nu j = DiffSign.zero)),
              (fun nu' k => if k = a then s else nu' k) x =
                (fun nu' k => if k = a then s else nu' k) y' → x = y' := by
            intro x hx y' hy' hxy
            funext k
            by_cases hk : k = a
            · have hx0 : x a = DiffSign.zero := (Finset.mem_filter.mp hx).2 a ha
              have hy0 : y' a = DiffSign.zero := (Finset.mem_filter.mp hy').2 a ha
              subst hk
              rw [hx0, hy0]
            · have hstep := congrFun hxy k
              simpa [hk] using hstep
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun nu' _ => ?_)
          show (∏ k : Fin d, if k ∈ insert a T then
              |DiffSign.weight (if k = a then s else nu' k)| else (1 : ℝ))
            = |DiffSign.weight s| *
              (∏ k : Fin d, if k ∈ T then |DiffSign.weight (nu' k)| else (1 : ℝ))
          rw [hprod_insert T a ha (fun k => |DiffSign.weight (if k = a then s else nu' k)|)]
          have hcongr : (∏ k : Fin d, if k ∈ T then
                |DiffSign.weight (if k = a then s else nu' k)| else (1 : ℝ))
              = ∏ k : Fin d, if k ∈ T then |DiffSign.weight (nu' k)| else (1 : ℝ) := by
            refine Finset.prod_congr rfl (fun k _ => ?_)
            by_cases hk : k ∈ T
            · have hka : k ≠ a := fun hq => ha (hq ▸ hk)
              simp [hk, hka]
            · simp [hk]
          rw [hcongr]
          simp
        rw [hU, Finset.sum_union hdisjA, Finset.sum_union hdisjB, hfi DiffSign.neg,
          hfi DiffSign.zero, hfi DiffSign.pos, ih]
        have hc : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem ha
        rw [hc, pow_succ]
        have e1 : |DiffSign.weight DiffSign.neg| = 1 / 2 := by norm_num [DiffSign.weight]
        have e2 : |DiffSign.weight DiffSign.zero| = 1 := by norm_num [DiffSign.weight]
        have e3 : |DiffSign.weight DiffSign.pos| = 1 / 2 := by norm_num [DiffSign.weight]
        rw [e1, e2, e3]
        ring

  have hmain : ∀ (J : Finset (Fin d)) (lam : Fin d → ℝ) (y : Fin d → ℝ),
      y ∈ unitCube d →
      (∀ k ∈ J, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2) →
      (∀ k ∈ J, 0 ≤ lam k) → (∀ k ∈ J, lam k ≤ 2) →
      (∑ k ∈ J, lam k) ≤ s →
      |∑ nu ∈ (Finset.univ.filter
            (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
          (∏ k : Fin d, if k ∈ J then DiffSign.weight (nu k) else (1 : ℝ)) *
            f (fun k : Fin d => y k + eps (nu k) * (h k / 2))|
        ≤ (2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro lam y hy _ _ _ _
        have hset : (Finset.univ.filter (fun nu : Fin d → DiffSign =>
            ∀ j : Fin d, j ∉ (∅ : Finset (Fin d)) → nu j = DiffSign.zero)) =
            ({fun _ => DiffSign.zero} : Finset (Fin d → DiffSign)) := by
          ext nu
          constructor
          · intro hnu
            have h' : nu = fun _ : Fin d => DiffSign.zero := by
              funext j
              exact (Finset.mem_filter.mp hnu).2 j (by simp)
            rw [h']
            simp
          · intro hnu
            simp only [Finset.mem_singleton] at hnu
            rw [hnu]
            simp
        have hL : (∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ (∅ : Finset (Fin d)) → nu j = DiffSign.zero)),
            (∏ k : Fin d, if k ∈ (∅ : Finset (Fin d)) then DiffSign.weight (nu k) else (1 : ℝ)) *
              f (fun k : Fin d => y k + eps (nu k) * (h k / 2))) = f y := by
          rw [hset]
          simp [eps]
        have hR : (2 : ℝ) ^ (∅ : Finset (Fin d)).card *
            ∏ k ∈ (∅ : Finset (Fin d)), (h k) ^ (lam k) = 1 := by
          simp
        rw [hL, hR]
        simpa using hf_bound y hy
    | insert a J ha ih =>
        intro lam y hy hadm hnn hle hsum
        have hU : (Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ insert a J → nu j = DiffSign.zero)) =
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.neg else nu' k)) ∪
            (((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.zero else nu' k)) ∪
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
              (fun nu' k => if k = a then DiffSign.pos else nu' k))) := by
          ext nu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · intro hnu
            have key : ∀ j : Fin d, j ∉ J →
                (fun k : Fin d => if k = a then DiffSign.zero else nu k) j = DiffSign.zero := by
              intro j hj
              by_cases hja : j = a
              · simp [hja]
              · simp only [hja, if_false]
                exact hnu j (by
                  simp only [Finset.mem_insert, not_or]
                  exact ⟨hja, hj⟩)
            cases hsa : nu a
            · exact Or.inl ⟨_, key, by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩
            · exact Or.inr (Or.inl ⟨_, key,
                by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩)
            · exact Or.inr (Or.inr ⟨_, key,
                by funext k; by_cases hk : k = a <;> simp [hk, hsa]⟩)
          · rintro (⟨nu', hn', hEq⟩ | ⟨nu', hn', hEq⟩ | ⟨nu', hn', hEq⟩)
            all_goals
              intro j hj
              have hja : j ≠ a := by
                intro h
                exact hj (by simp [h])
              have hjJ : j ∉ J := by
                intro h
                exact hj (Finset.mem_insert_of_mem h)
              rw [← hEq]
              simp only [hja, if_false]
              exact hn' j hjJ
        have hfibprod : ∀ (s : DiffSign) (nu' : Fin d → DiffSign),
            (∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (if k = a then s else nu' k)
                else (1 : ℝ))
              = DiffSign.weight s * ∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ) := by
          intro s nu'
          rw [hprod_mem (insert a J) (fun k => DiffSign.weight (if k = a then s else nu' k)),
            Finset.prod_insert ha, ← hprod_mem J (fun k =>
              DiffSign.weight (if k = a then s else nu' k))]
          have hcongr : (∏ k : Fin d, if k ∈ J then
                DiffSign.weight (if k = a then s else nu' k) else (1 : ℝ))
              = ∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ) := by
            refine Finset.prod_congr rfl (fun k _ => ?_)
            by_cases hk : k ∈ J
            · have hka : k ≠ a := fun hq => ha (hq ▸ hk)
              simp [hk, hka]
            · simp [hk]
          rw [hcongr]
          simp
        have hfibpt : ∀ (s : DiffSign) (nu' : Fin d → DiffSign), nu' a = DiffSign.zero →
            (fun k : Fin d => y k + eps (if k = a then s else nu' k) * (h k / 2))
              = fun k : Fin d =>
                (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2) := by
          intro s nu' hza
          funext k
          by_cases hk : k = a
          · subst hk
            simp [hza, eps]
          · simp only [hk, if_false]
        have hfib : ∀ s : DiffSign,
            (∑ nu ∈ ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                  (fun nu' k => if k = a then s else nu' k)),
              ((∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (nu k) else (1 : ℝ)) *
                f (fun k : Fin d => y k + eps (nu k) * (h k / 2))))
            = DiffSign.weight s *
              (∑ nu' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
              (∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)) *
                f (fun k : Fin d =>
                  (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2))) := by
          intro s
          have hinj : ∀ x ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
              ∀ y' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
              (fun nu' k => if k = a then s else nu' k) x =
                (fun nu' k => if k = a then s else nu' k) y' → x = y' := by
            intro x hx y' hy' hxy
            funext k
            by_cases hk : k = a
            · have hx0 : x a = DiffSign.zero := (Finset.mem_filter.mp hx).2 a ha
              have hy0 : y' a = DiffSign.zero := (Finset.mem_filter.mp hy').2 a ha
              subst hk
              rw [hx0, hy0]
            · have hstep := congrFun hxy k
              simpa [hk] using hstep
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun nu' hnu' => ?_)
          have hza : nu' a = DiffSign.zero := (Finset.mem_filter.mp hnu').2 a ha
          show (∏ k : Fin d, if k ∈ insert a J then
                DiffSign.weight (if k = a then s else nu' k) else (1 : ℝ)) *
              f (fun k : Fin d => y k + eps (if k = a then s else nu' k) * (h k / 2))
            = DiffSign.weight s *
              ((∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)) *
                f (fun k : Fin d =>
                  (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2)))
          rw [hfibprod s nu', hfibpt s nu' hza]
          ring
        have hdisjA : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.neg else nu' k))
            (((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.zero else nu' k)) ∪
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.pos else nu' k))) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rw [Finset.mem_image] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz'
          have hza : (fun k : Fin d => if k = a then DiffSign.neg else x k) a = DiffSign.neg := by
            simp
          rcases hz' with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
          · rw [← hyz] at hza
            simp at hza
          · rw [← hyz] at hza
            simp at hza
        have hdisjB : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.zero else nu' k))
            ((Finset.univ.filter (fun nu : Fin d → DiffSign =>
              ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)).image
                (fun nu' k => if k = a then DiffSign.pos else nu' k)) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rw [Finset.mem_image] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          rw [Finset.mem_image] at hz'
          have hza : (fun k : Fin d => if k = a then DiffSign.zero else x k) a = DiffSign.zero := by
            simp
          obtain ⟨y, hy, hyz⟩ := hz'
          rw [← hyz] at hza
          simp at hza
        by_cases hazero : lam a = 0
        · have hsumJ : (∑ k ∈ J, lam k) ≤ s := by
            have h1 : (∑ k ∈ insert a J, lam k) = ∑ k ∈ J, lam k := by
              rw [Finset.sum_insert ha, hazero, zero_add]
            rw [h1] at hsum
            exact hsum
          let Sfn : DiffSign → ℝ := fun s =>
            ∑ nu' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
              (∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)) *
                f (fun k : Fin d =>
                  (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2))
          have hcentcube : ∀ s : DiffSign,
              (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) ∈ unitCube d := by
            intro s k
            by_cases hk : k = a
            · have hmem := hadm a (by simp)
              obtain ⟨hlo, hhi⟩ := hmem
              have hp := hh_pos a
              have hle1 := hh_le_one a
              have hgoal : y a + eps s * (h a / 2) ∈ Set.Icc (0 : ℝ) 1 := by
                rcases eps_cases s with e | e | e <;> rw [e] <;> constructor <;> linarith
              simpa [hk] using hgoal
            · simp only [hk, if_false]
              exact hy k
          have hcentadm : ∀ s : DiffSign, ∀ k ∈ J,
              h k / 2 ≤ (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) k ∧
                (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) k
                  ≤ 1 - h k / 2 := by
            intro s k hk
            have hka : k ≠ a := fun hq => ha (hq ▸ hk)
            simpa only [hka, if_false] using hadm k (by simp [hk])
          have hSb : ∀ s : DiffSign,
              |Sfn s| ≤ (2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k) := by
            intro s
            exact ih lam (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k)
              (hcentcube s) (hcentadm s)
              (fun k hk => hnn k (by simp [hk])) (fun k hk => hle k (by simp [hk])) hsumJ
          have hw1 : |DiffSign.weight DiffSign.neg| = 1 / 2 := by norm_num [DiffSign.weight]
          have hw2 : |DiffSign.weight DiffSign.zero| = 1 := by norm_num [DiffSign.weight]
          have hw3 : |DiffSign.weight DiffSign.pos| = 1 / 2 := by norm_num [DiffSign.weight]
          have b1 : |DiffSign.weight DiffSign.neg * Sfn DiffSign.neg| ≤
              (1 / 2) * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k)) := by
            rw [abs_mul, hw1]
            linarith [hSb DiffSign.neg]
          have b2 : |DiffSign.weight DiffSign.zero * Sfn DiffSign.zero| ≤
              (2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k) := by
            rw [abs_mul, hw2, one_mul]
            exact hSb DiffSign.zero
          have b3 : |DiffSign.weight DiffSign.pos * Sfn DiffSign.pos| ≤
              (1 / 2) * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k)) := by
            rw [abs_mul, hw3]
            linarith [hSb DiffSign.pos]
          have hfin : |DiffSign.weight DiffSign.neg * Sfn DiffSign.neg +
                (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                  DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)| ≤
              (2 : ℝ) ^ (insert a J).card * ∏ k ∈ insert a J, (h k) ^ (lam k) := by
            have htr := abs_add_le (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero)
              (DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)
            have htr1 := abs_add_le (DiffSign.weight DiffSign.neg * Sfn DiffSign.neg)
              (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)
            have hcard : (insert a J).card = J.card + 1 := Finset.card_insert_of_notMem ha
            have hprod : (∏ k ∈ insert a J, (h k) ^ (lam k)) = ∏ k ∈ J, (h k) ^ (lam k) := by
              rw [Finset.prod_insert ha, hazero, Real.rpow_zero, one_mul]
            have hPeq : (2 : ℝ) ^ (J.card + 1) * ∏ k ∈ J, (h k) ^ (lam k)
                = 2 * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k)) := by
              rw [pow_succ]
              ring
            rw [hcard, hprod, hPeq]
            linarith [htr, htr1, b1, b2, b3]
          rw [hU, Finset.sum_union hdisjA, Finset.sum_union hdisjB, hfib DiffSign.neg,
            hfib DiffSign.zero, hfib DiffSign.pos]
          exact hfin
        · have hnnJ : ∀ k ∈ J, 0 ≤ lam k := fun k hk => hnn k (Finset.mem_insert_of_mem hk)
          have hlampos : 0 < lam a := lt_of_le_of_ne (hnn a (by simp)) (Ne.symm hazero)
          have hkey : ∀ (T : Finset (Fin d)), (∀ k ∈ T, 0 ≤ lam k) →
              (0 ≤ ∑ k ∈ T, lam k) ∧ ((∑ k ∈ T, lam k) = 0 → ∀ k ∈ T, lam k = 0) := by
            intro T
            induction T using Finset.induction_on with
            | empty =>
                intro _
                exact ⟨by simp, by intro _ k hk; exact absurd hk (by simp)⟩
            | insert b T hb ihT =>
                intro hnnT
                obtain ⟨hTnn, hTz⟩ := ihT (fun k hk => hnnT k (Finset.mem_insert_of_mem hk))
                have hbnn : 0 ≤ lam b := hnnT b (by simp)
                constructor
                · rw [Finset.sum_insert hb]
                  linarith
                · intro hsumT k hkT
                  rw [Finset.sum_insert hb] at hsumT
                  have hb0 : lam b = 0 := by linarith
                  have hT0 : (∑ i ∈ T, lam i) = 0 := by linarith
                  rcases Finset.mem_insert.mp hkT with hkb | hkT'
                  · rw [hkb]
                    exact hb0
                  · exact hTz hT0 k hkT'
          have hAbsProd : ∀ (g : Fin d → ℝ), |∏ k : Fin d, g k| = ∏ k : Fin d, |g k| := by
            intro g
            have hgen : ∀ (T : Finset (Fin d)), |∏ k ∈ T, g k| = ∏ k ∈ T, |g k| := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp
              | insert b T hb ihT =>
                  rw [Finset.prod_insert hb, Finset.prod_insert hb, abs_mul, ihT]
            exact hgen Finset.univ
          let FJ : Finset (Fin d → DiffSign) := Finset.univ.filter
            (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)
          let cJ : (Fin d → DiffSign) → ℝ := fun nu' =>
            ∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)
          let Zp : (Fin d → DiffSign) → DiffSign → Fin d → ℝ := fun nu' s k =>
            (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2)
          let Sfn : DiffSign → ℝ := fun s => ∑ nu' ∈ FJ, cJ nu' * f (Zp nu' s)
          have habsc : ∀ nu' : Fin d → DiffSign,
              |cJ nu'| = ∏ k : Fin d, if k ∈ J then |DiffSign.weight (nu' k)| else (1 : ℝ) := by
            intro nu'
            have h1 : cJ nu' = ∏ k : Fin d,
                (if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)) := rfl
            rw [h1, hAbsProd]
            refine Finset.prod_congr rfl (fun k _ => ?_)
            by_cases hk : k ∈ J
            · simp [hk]
            · simp [hk]
          have hsumabs : (∑ nu' ∈ FJ, |cJ nu'|) = (2 : ℝ) ^ J.card := by
            have hstep : (∑ nu' ∈ FJ, |cJ nu'|) = ∑ nu' ∈ FJ,
                (∏ k : Fin d, if k ∈ J then |DiffSign.weight (nu' k)| else (1 : ℝ)) :=
              Finset.sum_congr rfl (fun nu' _ => habsc nu')
            rw [hstep]
            exact habsW J
          have hlamle : lam a ≤ s := by
            have h1 : lam a ≤ ∑ k ∈ insert a J, lam k := by
              rw [Finset.sum_insert ha]
              linarith [(hkey J hnnJ).1]
            linarith [hsum]
          have hresMin : |∑ nu ∈ (Finset.univ.filter
                (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert a J → nu j = DiffSign.zero)),
              (∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (nu k) else (1 : ℝ)) *
                f (fun k : Fin d => y k + eps (nu k) * (h k / 2))|
            ≤ (2 : ℝ) ^ J.card * (h a / 2) ^ (min 2 s) := by
            have hZpCube : ∀ (nu' : Fin d → DiffSign), nu' ∈ FJ → ∀ s : DiffSign,
                Zp nu' s ∈ unitCube d := by
              intro nu' hnu' s k
              have hza : nu' a = DiffSign.zero := (Finset.mem_filter.mp hnu').2 a ha
              show (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2)
                ∈ Set.Icc (0 : ℝ) 1
              by_cases hka : k = a
              · have hzak : nu' k = DiffSign.zero := by rw [hka]; exact hza
                rw [if_pos hka, hzak]
                obtain ⟨hlo, hhi⟩ := hadm a (by simp)
                have hp := hh_pos a
                have hle1 := hh_le_one a
                have hgoal : y a + eps s * (h a / 2) ∈ Set.Icc (0 : ℝ) 1 := by
                  rcases eps_cases s with e | e | e <;> rw [e] <;> constructor <;> linarith
                have hz0 : eps DiffSign.zero = 0 := by simp [eps]
                rw [hz0]
                simpa using hgoal
              · rw [if_neg hka]
                by_cases hkJ : k ∈ J
                · obtain ⟨hlo, hhi⟩ := hadm k (Finset.mem_insert_of_mem hkJ)
                  have hp := hh_pos k
                  have hle1 := hh_le_one k
                  rcases eps_cases (nu' k) with e | e | e <;> rw [e] <;> constructor <;> linarith
                · have hzk : nu' k = DiffSign.zero := (Finset.mem_filter.mp hnu').2 k hkJ
                  rw [hzk]
                  simpa [eps] using hy k
            have hZpNeg : ∀ (nu' : Fin d → DiffSign), nu' a = DiffSign.zero →
                (fun j : Fin d => if j = a then Zp nu' DiffSign.zero j - (h a / 2)
                  else Zp nu' DiffSign.zero j) = Zp nu' DiffSign.neg := by
              intro nu' hza
              funext j
              by_cases hj : j = a
              · rw [hj]
                have hz0 : eps DiffSign.zero = 0 := by simp [eps]
                have hneg : eps DiffSign.neg = -1 := by simp [eps]
                simp [Zp, hza, hz0, hneg] <;> ring
              · simp [Zp, hj]
            have hZpPos : ∀ (nu' : Fin d → DiffSign), nu' a = DiffSign.zero →
                (fun j : Fin d => if j = a then Zp nu' DiffSign.zero j + (h a / 2)
                  else Zp nu' DiffSign.zero j) = Zp nu' DiffSign.pos := by
              intro nu' hza
              funext j
              by_cases hj : j = a
              · rw [hj]
                have hz0 : eps DiffSign.zero = 0 := by simp [eps]
                have hpos : eps DiffSign.pos = 1 := by simp [eps]
                simp [Zp, hza, hz0, hpos] <;> ring
              · simp [Zp, hj]
            have hwn : DiffSign.weight DiffSign.neg = -(1 / 2) := by norm_num [DiffSign.weight]
            have hwz : DiffSign.weight DiffSign.zero = 1 := by norm_num [DiffSign.weight]
            have hwp : DiffSign.weight DiffSign.pos = -(1 / 2) := by norm_num [DiffSign.weight]
            have hbound : ∀ nu' ∈ FJ,
                |f (Zp nu' DiffSign.zero) + (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.pos)| ≤ (h a / 2) ^ (min 2 s) := by
              intro nu' hnu'
              have hza : nu' a = DiffSign.zero := (Finset.mem_filter.mp hnu').2 a ha
              have hc0 := hZpCube nu' hnu' DiffSign.zero
              have htpos : 0 < h a / 2 := by linarith [hh_pos a]
              have htle1 : h a / 2 ≤ 1 := by linarith [hh_pos a, hh_le_one a]
              have ht1 : |h a / 2| ≤ 1 := by
                rw [abs_of_pos htpos]
                linarith [hh_le_one a]
              have habs : |h a / 2| = h a / 2 := abs_of_pos htpos
              have hneg : (fun j : Fin d => if j = a then Zp nu' DiffSign.zero j - (h a / 2)
                  else Zp nu' DiffSign.zero j) ∈ unitCube d := by
                rw [hZpNeg nu' hza]
                exact hZpCube nu' hnu' DiffSign.neg
              have hposc : (fun j : Fin d => if j = a then Zp nu' DiffSign.zero j + (h a / 2)
                  else Zp nu' DiffSign.zero j) ∈ unitCube d := by
                rw [hZpPos nu' hza]
                exact hZpCube nu' hnu' DiffSign.pos
              have hcont : Continuous fun x : ℝ => (h a / 2) ^ x := by
                have hfun : (fun x : ℝ => (h a / 2) ^ x)
                    = fun x : ℝ => Real.exp (Real.log (h a / 2) * x) := by
                  funext x
                  rw [Real.rpow_def_of_pos htpos]
                rw [hfun]
                exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
              have hminpos : (0 : ℝ) < min 2 s := lt_min (by norm_num) hs
              haveI : (nhdsWithin (min 2 s) (Set.Ioo (0 : ℝ) (min 2 s))).NeBot :=
                right_nhdsWithin_Ioo_neBot hminpos
              have htend : Filter.Tendsto (fun x : ℝ => (h a / 2) ^ x)
                  (nhdsWithin (min 2 s) (Set.Ioo (0 : ℝ) (min 2 s)))
                  (nhds ((h a / 2) ^ (min 2 s))) :=
                hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hev : Filter.Eventually
                  (fun x : ℝ => |f (Zp nu' DiffSign.zero) + (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                    (-(1 / 2)) * f (Zp nu' DiffSign.pos)| ≤ (h a / 2) ^ x)
                  (nhdsWithin (min 2 s) (Set.Ioo (0 : ℝ) (min 2 s))) := by
                filter_upwards [self_mem_nhdsWithin] with x hx
                have hx0 : 0 < x := hx.1
                have hx2 : x < 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
                have hxs : x < s := lt_of_lt_of_le hx.2 (min_le_right _ _)
                have hqs : ((∑ j : Fin d, (fun _ : Fin d => (0 : ℕ)) j : ℕ) : ℝ) + x < s := by
                  simpa using hxs
                have hch := statopia_math_node_1292355002_04a03b6e d hd s hs f hfB
                  (fun _ : Fin d => (0 : ℕ)) x hx0 hx2 hqs a (h a / 2) ht1
                  (Zp nu' DiffSign.zero) hc0 hneg hposc
                rw [hpd_zero, hZpNeg nu' hza, hZpPos nu' hza, habs] at hch
                have hconv : f (Zp nu' DiffSign.zero) + (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                      (-(1 / 2)) * f (Zp nu' DiffSign.pos)
                    = f (Zp nu' DiffSign.zero) - (1 / 2) * f (Zp nu' DiffSign.neg) -
                      (1 / 2) * f (Zp nu' DiffSign.pos) := by ring
                rw [hconv]
                exact hch
              exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
            have hmerge : DiffSign.weight DiffSign.neg * Sfn DiffSign.neg +
                  (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                    DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)
                = ∑ nu' ∈ FJ, cJ nu' * (f (Zp nu' DiffSign.zero) +
                    (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                    (-(1 / 2)) * f (Zp nu' DiffSign.pos)) := by
              rw [hwn, hwz, hwp]
              have e1 : (-(1 / 2)) * Sfn DiffSign.neg
                  = ∑ nu' ∈ FJ, cJ nu' * ((-(1 / 2)) * f (Zp nu' DiffSign.neg)) := by
                rw [show Sfn DiffSign.neg
                  = ∑ nu' ∈ FJ, cJ nu' * f (Zp nu' DiffSign.neg) from rfl, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun nu' _ => by ring)
              have e2 : (1 : ℝ) * Sfn DiffSign.zero
                  = ∑ nu' ∈ FJ, cJ nu' * f (Zp nu' DiffSign.zero) := by
                rw [one_mul]
              have e3 : (-(1 / 2)) * Sfn DiffSign.pos
                  = ∑ nu' ∈ FJ, cJ nu' * ((-(1 / 2)) * f (Zp nu' DiffSign.pos)) := by
                rw [show Sfn DiffSign.pos
                  = ∑ nu' ∈ FJ, cJ nu' * f (Zp nu' DiffSign.pos) from rfl, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun nu' _ => by ring)
              rw [e1, e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun nu' _ => by ring)
            have hA : |∑ nu' ∈ FJ, cJ nu' * (f (Zp nu' DiffSign.zero) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.neg) + (-(1 / 2)) * f (Zp nu' DiffSign.pos))|
                ≤ ∑ nu' ∈ FJ, |cJ nu' * (f (Zp nu' DiffSign.zero) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.pos))| :=
              Finset.abs_sum_le_sum_abs _ _
            have hB : (∑ nu' ∈ FJ, |cJ nu' * (f (Zp nu' DiffSign.zero) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.neg) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.pos))|)
                ≤ ∑ nu' ∈ FJ, |cJ nu'| * (h a / 2) ^ (min 2 s) :=
              Finset.sum_le_sum (fun nu' hnu' => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hbound nu' hnu') (abs_nonneg _))
            have hC : (∑ nu' ∈ FJ, |cJ nu'| * (h a / 2) ^ (min 2 s))
                = (2 : ℝ) ^ J.card * (h a / 2) ^ (min 2 s) := by
              have h1 : (∑ nu' ∈ FJ, |cJ nu'| * (h a / 2) ^ (min 2 s))
                  = ∑ nu' ∈ FJ, (h a / 2) ^ (min 2 s) * |cJ nu'| :=
                Finset.sum_congr rfl (fun nu' _ => by ring)
              rw [h1, ← Finset.mul_sum, hsumabs]
              ring
            have hsum3 : |∑ nu' ∈ FJ, cJ nu' * (f (Zp nu' DiffSign.zero) +
                  (-(1 / 2)) * f (Zp nu' DiffSign.neg) + (-(1 / 2)) * f (Zp nu' DiffSign.pos))|
                ≤ (2 : ℝ) ^ J.card * (h a / 2) ^ (min 2 s) := by
              rw [hC] at hB
              exact le_trans hA hB
            rw [hU, Finset.sum_union hdisjA, Finset.sum_union hdisjB, hfib DiffSign.neg,
              hfib DiffSign.zero, hfib DiffSign.pos]
            show |DiffSign.weight DiffSign.neg * Sfn DiffSign.neg +
                  (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                    DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)| ≤
                (2 : ℝ) ^ J.card * (h a / 2) ^ (min 2 s)
            rw [hmerge]
            exact hsum3
          have hres : |∑ nu ∈ (Finset.univ.filter
                (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert a J → nu j = DiffSign.zero)),
              (∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (nu k) else (1 : ℝ)) *
                f (fun k : Fin d => y k + eps (nu k) * (h k / 2))|
            ≤ (2 : ℝ) ^ J.card * (h a / 2) ^ (lam a) := by
            have hstep : (2 : ℝ) ^ J.card * (h a / 2) ^ (min 2 s)
                ≤ (2 : ℝ) ^ J.card * (h a / 2) ^ (lam a) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge (by linarith [hh_pos a])
                  (by linarith [hh_pos a, hh_le_one a])
                  (le_min (hle a (by simp)) hlamle))
                (le_of_lt (pow_pos (show (0 : ℝ) < 2 by norm_num) J.card))
            exact le_trans hresMin hstep
          have hA0 : ∀ (mu : Fin d → ℝ), (∀ k ∈ J, 0 ≤ mu k) → (∀ k ∈ J, mu k ≤ 2) →
              (∑ k ∈ J, mu k) ≤ s →
              |∑ nu ∈ (Finset.univ.filter
                (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert a J → nu j = DiffSign.zero)),
                (∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (nu k) else (1 : ℝ)) *
                  f (fun k : Fin d => y k + eps (nu k) * (h k / 2))|
                ≤ 2 * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k)) := by
            intro mu hmu0 hmu2 hmusum
            let Sfn : DiffSign → ℝ := fun s =>
              ∑ nu' ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign =>
                  ∀ j : Fin d, j ∉ J → nu j = DiffSign.zero)),
                (∏ k : Fin d, if k ∈ J then DiffSign.weight (nu' k) else (1 : ℝ)) *
                  f (fun k : Fin d =>
                    (if k = a then y a + eps s * (h a / 2) else y k) + eps (nu' k) * (h k / 2))
            have hcentcube : ∀ s : DiffSign,
                (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) ∈ unitCube d := by
              intro s k
              by_cases hk : k = a
              · have hmem := hadm a (by simp)
                obtain ⟨hlo, hhi⟩ := hmem
                have hp := hh_pos a
                have hle1 := hh_le_one a
                have hgoal : y a + eps s * (h a / 2) ∈ Set.Icc (0 : ℝ) 1 := by
                  rcases eps_cases s with e | e | e <;> rw [e] <;> constructor <;> linarith
                simpa [hk] using hgoal
              · simp only [hk, if_false]
                exact hy k
            have hcentadm : ∀ s : DiffSign, ∀ k ∈ J,
                h k / 2 ≤ (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) k ∧
                  (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k) k
                    ≤ 1 - h k / 2 := by
              intro s k hk
              have hka : k ≠ a := fun hq => ha (hq ▸ hk)
              simpa only [hka, if_false] using hadm k (by simp [hk])
            have hSb : ∀ s : DiffSign,
                |Sfn s| ≤ (2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k) := by
              intro s
              exact ih mu (fun k : Fin d => if k = a then y a + eps s * (h a / 2) else y k)
                (hcentcube s) (hcentadm s) hmu0 hmu2 hmusum
            have hw1 : |DiffSign.weight DiffSign.neg| = 1 / 2 := by norm_num [DiffSign.weight]
            have hw2 : |DiffSign.weight DiffSign.zero| = 1 := by norm_num [DiffSign.weight]
            have hw3 : |DiffSign.weight DiffSign.pos| = 1 / 2 := by norm_num [DiffSign.weight]
            have b1 : |DiffSign.weight DiffSign.neg * Sfn DiffSign.neg| ≤
                (1 / 2) * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k)) := by
              rw [abs_mul, hw1]
              linarith [hSb DiffSign.neg]
            have b2 : |DiffSign.weight DiffSign.zero * Sfn DiffSign.zero| ≤
                (2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k) := by
              rw [abs_mul, hw2, one_mul]
              exact hSb DiffSign.zero
            have b3 : |DiffSign.weight DiffSign.pos * Sfn DiffSign.pos| ≤
                (1 / 2) * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k)) := by
              rw [abs_mul, hw3]
              linarith [hSb DiffSign.pos]
            have hfin : |DiffSign.weight DiffSign.neg * Sfn DiffSign.neg +
                  (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                    DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)|
                ≤ 2 * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k)) := by
              have htr := abs_add_le (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero)
                (DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)
              have htr1 := abs_add_le (DiffSign.weight DiffSign.neg * Sfn DiffSign.neg)
                (DiffSign.weight DiffSign.zero * Sfn DiffSign.zero +
                  DiffSign.weight DiffSign.pos * Sfn DiffSign.pos)
              linarith [htr, htr1, b1, b2, b3]
            rw [hU, Finset.sum_union hdisjA, Finset.sum_union hdisjB, hfib DiffSign.neg,
              hfib DiffSign.zero, hfib DiffSign.pos]
            exact hfin
          have hprod_nn : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ),
              (∀ k ∈ T, 0 ≤ g k) → 0 ≤ ∏ k ∈ T, g k := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro g _; simp
            | insert b T hb ihT =>
                intro g hg
                rw [Finset.prod_insert hb]
                exact mul_nonneg (hg b (by simp))
                  (ihT g (fun k hk => hg k (Finset.mem_insert_of_mem hk)))
          have hprod_rpow : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ) (c : ℝ),
              (∀ k ∈ T, 0 ≤ g k) → (∏ k ∈ T, g k) ^ c = ∏ k ∈ T, (g k) ^ c := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro g c _; simp
            | insert b T hb ihT =>
                intro g c hg
                rw [Finset.prod_insert hb, Finset.prod_insert hb,
                  Real.mul_rpow (hg b (by simp))
                    (hprod_nn T g (fun k hk => hg k (Finset.mem_insert_of_mem hk))),
                  ihT g c (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
          have hinterp : ∀ (A B1 B0 t : ℝ), 0 ≤ A → A ≤ B1 → A ≤ B0 → 0 < B1 → 0 < B0 →
              0 ≤ t → t ≤ 1 → A ≤ B1 ^ (1 - t) * B0 ^ t := by
            intro A B1 B0 t hA hAB1 hAB0 hB1 hB0 ht0 ht1
            have hid : ∀ B : ℝ, 0 < B → B ^ (1 - t) * B ^ t = B := by
              intro B hB
              rw [← Real.rpow_add hB]
              rw [show 1 - t + t = 1 by ring, Real.rpow_one]
            rcases le_total B1 B0 with hle | hle
            · calc A ≤ B1 := hAB1
                _ = B1 ^ (1 - t) * B1 ^ t := (hid B1 hB1).symm
                _ ≤ B1 ^ (1 - t) * B0 ^ t :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (le_of_lt hB1) hle ht0)
                      (Real.rpow_nonneg (le_of_lt hB1) _)
            · calc A ≤ B0 := hAB0
                _ = B0 ^ (1 - t) * B0 ^ t := (hid B0 hB0).symm
                _ ≤ B1 ^ (1 - t) * B0 ^ t := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hB0) _)
                    exact Real.rpow_le_rpow (le_of_lt hB0) hle (by linarith)
          by_cases hJs : (∑ k ∈ J, lam k) = 0
          · have hzeroJ : ∀ k ∈ J, lam k = 0 := (hkey J hnnJ).2 hJs
            have hprod1 : (∏ k ∈ J, (h k) ^ (lam k)) = 1 := by
              have hc : (∏ k ∈ J, (h k) ^ (lam k)) = ∏ k ∈ J, (1 : ℝ) :=
                Finset.prod_congr rfl (fun k hk => by rw [hzeroJ k hk, Real.rpow_zero])
              rw [hc]
              simp
            have hkey2 : (h a / 2) ^ (lam a) ≤ 2 * (h a) ^ (lam a) := by
              have h1 : (h a / 2) ^ (lam a) ≤ (h a) ^ (lam a) :=
                Real.rpow_le_rpow (by linarith [hh_pos a]) (by linarith [hh_pos a])
                  (le_of_lt hlampos)
              have h2 : 0 ≤ (h a) ^ (lam a) := Real.rpow_nonneg (le_of_lt (hh_pos a)) _
              linarith
            have hcard : (insert a J).card = J.card + 1 := Finset.card_insert_of_notMem ha
            have hprodi : (∏ k ∈ insert a J, (h k) ^ (lam k))
                = (h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k) := Finset.prod_insert ha
            rw [hcard, hprodi, hprod1, mul_one, pow_succ]
            have hstep : (2 : ℝ) ^ J.card * (h a / 2) ^ (lam a)
                ≤ (2 : ℝ) ^ J.card * 2 * (h a) ^ (lam a) :=
              calc (2 : ℝ) ^ J.card * (h a / 2) ^ (lam a)
                  ≤ (2 : ℝ) ^ J.card * (2 * (h a) ^ (lam a)) :=
                    mul_le_mul_of_nonneg_left hkey2 (le_of_lt (pow_pos (by norm_num) J.card))
                _ = (2 : ℝ) ^ J.card * 2 * (h a) ^ (lam a) := by ring
            exact le_trans hres hstep
          · by_cases hP : 1 ≤ 2 ^ (1 + lam a) * ∏ k ∈ J, (h k) ^ (lam k)
            · have hcard : (insert a J).card = J.card + 1 := Finset.card_insert_of_notMem ha
              have hprodi : (∏ k ∈ insert a J, (h k) ^ (lam k))
                  = (h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k) := Finset.prod_insert ha
              rw [hcard, hprodi, pow_succ]
              have hY0 : 0 ≤ (h a) ^ (lam a) := Real.rpow_nonneg (le_of_lt (hh_pos a)) _
              have hZpos : 0 < (2 : ℝ) ^ (lam a) := Real.rpow_pos_of_pos (by norm_num) _
              have hmul : (h a / 2) ^ (lam a) * (2 : ℝ) ^ (lam a) = (h a) ^ (lam a) := by
                rw [← Real.mul_rpow (by linarith [hh_pos a]) (by norm_num : (0 : ℝ) ≤ 2)]
                rw [show h a / 2 * 2 = h a from by ring]
              have hZeq : (2 : ℝ) ^ (1 + lam a) = 2 * (2 : ℝ) ^ (lam a) := by
                rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
              have hPY : (h a) ^ (lam a) ≤
                  2 * ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k)) * (2 : ℝ) ^ (lam a) := by
                have h1 : (h a) ^ (lam a) ≤
                    (h a) ^ (lam a) * (2 ^ (1 + lam a) * ∏ k ∈ J, (h k) ^ (lam k)) :=
                  le_mul_of_one_le_right hY0 hP
                rw [hZeq] at h1
                calc (h a) ^ (lam a) ≤ (h a) ^ (lam a) *
                      ((2 * (2 : ℝ) ^ (lam a)) * ∏ k ∈ J, (h k) ^ (lam k)) := h1
                  _ = 2 * ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k))
                        * (2 : ℝ) ^ (lam a) := by ring
              have hXY : (h a / 2) ^ (lam a) * (2 : ℝ) ^ (lam a) ≤
                  (2 * ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k))) * (2 : ℝ) ^ (lam a) := by
                rw [hmul]
                exact hPY
              have hXle : (h a / 2) ^ (lam a)
                  ≤ 2 * ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k)) :=
                le_of_mul_le_mul_right hXY hZpos
              have hstep : (2 : ℝ) ^ J.card * (h a / 2) ^ (lam a)
                  ≤ 2 ^ J.card * 2 * ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k)) := by
                have h1 := mul_le_mul_of_nonneg_left hXle
                  (le_of_lt (pow_pos (show (0 : ℝ) < 2 by norm_num) J.card))
                linarith [h1]
              exact le_trans hres hstep
            · by_cases hjs2 : (∑ k ∈ J, lam k) = 0
              · exact absurd hjs2 hJs
              · by_cases hs2 : s ≤ 2
                · have hsumJ_le : ∑ i ∈ J, lam i ≤ s - lam a := by
                    have h3 : lam a + ∑ i ∈ J, lam i ≤ s := by
                      rw [← Finset.sum_insert ha]
                      exact hsum
                    linarith
                  have hsa_pos : 0 < s - lam a := by
                    have h3 : lam a + ∑ i ∈ J, lam i ≤ s := by
                      rw [← Finset.sum_insert ha]
                      exact hsum
                    have hsp : 0 < ∑ i ∈ J, lam i :=
                      lt_of_le_of_ne (hkey J hnnJ).1 (Ne.symm hjs2)
                    linarith
                  have hsne : s ≠ 0 := ne_of_gt hs
                  have hsane : s - lam a ≠ 0 := ne_of_gt hsa_pos
                  set theta : ℝ := (s - lam a) / s with hthetadef
                  set mu : Fin d → ℝ := fun k => lam k * s / (s - lam a) with hmudef
                  have hthetas : theta * s = s - lam a := by
                    rw [hthetadef, mul_comm ((s - lam a) / s) s]
                    exact mul_div_cancel₀ (s - lam a) hsne
                  have htheta_pos : 0 < theta := by
                    nlinarith [hthetas, hsa_pos, hs]
                  have htheta_le_one : theta ≤ 1 := by
                    have hcrit : theta * s ≤ 1 * s := by
                      rw [hthetas]
                      linarith
                    exact le_of_mul_le_mul_right hcrit hs
                  have htheta_s : s * (1 - theta) = lam a := by
                    nlinarith [hthetas]
                  have hmuth : ∀ k, mu k * theta = lam k := by
                    intro k
                    rw [hmudef, hthetadef]
                    field_simp
                  have hmu_nonneg : ∀ k ∈ J, 0 ≤ mu k := by
                    intro k hk
                    rw [hmudef]
                    exact div_nonneg (mul_nonneg (hnnJ k hk) (le_of_lt hs)) (le_of_lt hsa_pos)
                  have hmu_le_two : ∀ k ∈ J, mu k ≤ 2 := by
                    intro k hk
                    have h1 : lam k ≤ s - lam a :=
                      le_trans (Finset.single_le_sum (f := lam) (fun i hi => hnnJ i hi) hk) hsumJ_le
                    have hcrit : mu k * (s - lam a) ≤ 2 * (s - lam a) := by
                      have hid : mu k * (s - lam a) = lam k * s := by
                        rw [hmudef]
                        field_simp
                      rw [hid]
                      calc lam k * s ≤ (s - lam a) * s :=
                            mul_le_mul_of_nonneg_right h1 (le_of_lt hs)
                        _ ≤ (s - lam a) * 2 :=
                            mul_le_mul_of_nonneg_left hs2 (le_of_lt hsa_pos)
                        _ = 2 * (s - lam a) := by rw [mul_comm]
                    exact le_of_mul_le_mul_right hcrit hsa_pos
                  have hmu_sum : (∑ k ∈ J, mu k) ≤ s := by
                    have hkey_eq : (∑ k ∈ J, mu k) * (s - lam a) = (∑ k ∈ J, lam k) * s := by
                      rw [hmudef, Finset.sum_mul, Finset.sum_mul]
                      exact Finset.sum_congr rfl (fun k hk => by field_simp)
                    have hcrit : (∑ k ∈ J, mu k) * (s - lam a) ≤ s * (s - lam a) := by
                      rw [hkey_eq, mul_comm (∑ k ∈ J, lam k) s]
                      exact mul_le_mul_of_nonneg_left hsumJ_le (le_of_lt hs)
                    exact le_of_mul_le_mul_right hcrit hsa_pos
                  have hprod_pos : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ),
                      (∀ k ∈ T, 0 < g k) → 0 < ∏ k ∈ T, g k := by
                    intro T
                    induction T using Finset.induction_on with
                    | empty => intro g _; simp
                    | insert b T hb ihT =>
                        intro g hg
                        rw [Finset.prod_insert hb]
                        exact mul_pos (hg b (by simp))
                          (ihT g (fun k hk => hg k (Finset.mem_insert_of_mem hk)))
                  have hCpos : (0 : ℝ) < (2 : ℝ) ^ J.card * 2 := by
                    have h5 : (0 : ℝ) < (2 : ℝ) ^ J.card :=
                      pow_pos (show (0 : ℝ) < 2 by norm_num) J.card
                    linarith
                  have hmin2 : min (2 : ℝ) s = s :=
                    le_antisymm (min_le_right _ _) (le_min hs2 le_rfl)
                  rw [hmin2] at hresMin
                  have hB0raw := hA0 mu hmu_nonneg hmu_le_two hmu_sum
                  have he0 : 2 * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (mu k))
                      = (2 : ℝ) ^ J.card * 2 * ∏ k ∈ J, (h k) ^ (mu k) := by ring
                  rw [he0] at hB0raw
                  have hB1pos : (0 : ℝ) < (2 : ℝ) ^ J.card * (h a / 2) ^ s :=
                    mul_pos (pow_pos (by norm_num) J.card)
                      (Real.rpow_pos_of_pos (by linarith [hh_pos a]) s)
                  have hB0pos : (0 : ℝ) < (2 : ℝ) ^ J.card * 2 * ∏ k ∈ J, (h k) ^ (mu k) :=
                    mul_pos hCpos
                      (hprod_pos J (fun k => (h k) ^ (mu k))
                        (fun k _ => Real.rpow_pos_of_pos (hh_pos k) (mu k)))
                  have hstep1 := hinterp _ _ _ theta (abs_nonneg _) hresMin hB0raw
                    hB1pos hB0pos (le_of_lt htheta_pos) htheta_le_one
                  have hkey := statopia_math_node_755451564_d02c5d98 d J h mu lam (h a) (lam a)
                    s theta hs (hh_pos a) (hh_le_one a) hlampos htheta_pos htheta_le_one
                    htheta_s (fun k _ => hh_pos k) (fun k _ => hh_le_one k) hmuth
                  have hcardi : (insert a J).card = J.card + 1 :=
                    Finset.card_insert_of_notMem ha
                  have hprodi2 : (∏ k ∈ insert a J, (h k) ^ (lam k))
                      = (h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k) := Finset.prod_insert ha
                  rw [hcardi, hprodi2, pow_succ]
                  exact le_trans hstep1 hkey
                · by_cases ha1 : h a = 1
                  · have hsumJ : (∑ k ∈ J, lam k) ≤ s := by
                      have h3 : lam a + ∑ i ∈ J, lam i ≤ s := by
                        rw [← Finset.sum_insert ha]
                        exact hsum
                      linarith [hlampos]
                    have hcard : (insert a J).card = J.card + 1 :=
                      Finset.card_insert_of_notMem ha
                    have hprodi : (∏ k ∈ insert a J, (h k) ^ (lam k))
                        = (h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k) := Finset.prod_insert ha
                    rw [hcard, hprodi, pow_succ, ha1, Real.one_rpow, one_mul]
                    have hb := hA0 lam hnnJ
                      (fun k hk => hle k (Finset.mem_insert_of_mem hk)) hsumJ
                    have he : 2 * ((2 : ℝ) ^ J.card * ∏ k ∈ J, (h k) ^ (lam k))
                        = (2 : ℝ) ^ J.card * 2 * ∏ k ∈ J, (h k) ^ (lam k) := by ring
                    rw [he] at hb
                    exact hb
                  · by_cases hfit : lam a < 2 ∧ lam a < s - 2 * (J.card : ℝ)
                    · have hc := statopia_math_node_3571109950_130d18c5 d hd s hs f hfB h hh_pos
                          hh_le_one (fun _ : Fin d => (0 : ℕ)) J a (lam a) ha hlampos hfit.1
                          (by
                            have hz : (∑ j : Fin d, ((0 : ℕ) : ℝ)) = 0 := by simp
                            linarith [hfit.2]) y hy hadm
                      have h2 : (∏ k ∈ J, (h k) ^ 2) ≤ ∏ k ∈ J, (h k) ^ (lam k) := by
                        refine Finset.prod_le_prod (fun k _ => pow_nonneg (le_of_lt (hh_pos k)) 2)
                          (fun k hk => ?_)
                        rw [show (h k) ^ 2 = (h k) ^ (2 : ℝ) from by rw [Real.rpow_two]]
                        exact Real.rpow_le_rpow_of_exponent_ge (hh_pos k) (hh_le_one k)
                          (hle k (Finset.mem_insert_of_mem hk))
                      have hb : (1 / 8 : ℝ) ^ J.card * (h a / 2) ^ (lam a) * ∏ k ∈ J, (h k) ^ 2
                          ≤ (2 : ℝ) ^ (insert a J).card * ∏ k ∈ insert a J, (h k) ^ (lam k) := by
                        have hshape : (2 : ℝ) ^ (insert a J).card *
                              ∏ k ∈ insert a J, (h k) ^ (lam k)
                            = (2 : ℝ) ^ J.card * 2 *
                              ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k)) := by
                          rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
                        rw [hshape]
                        have hX : (1 / 8 : ℝ) ^ J.card * (h a / 2) ^ (lam a)
                            ≤ (2 : ℝ) ^ J.card * 2 * (h a) ^ (lam a) :=
                          mul_le_mul
                            (le_trans (pow_le_one₀ (by norm_num) (by norm_num))
                              (by have h3 : (1 : ℝ) ≤ 2 ^ J.card := one_le_pow₀ (by norm_num); linarith))
                            (Real.rpow_le_rpow (by linarith [hh_pos a]) (by linarith [hh_pos a])
                              (le_of_lt hlampos))
                            (Real.rpow_nonneg (by linarith [hh_pos a]) _)
                            (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
                        calc (1 / 8 : ℝ) ^ J.card * (h a / 2) ^ (lam a) * ∏ k ∈ J, (h k) ^ 2
                            ≤ ((2 : ℝ) ^ J.card * 2 * (h a) ^ (lam a)) *
                                ∏ k ∈ J, (h k) ^ (lam k) :=
                              mul_le_mul hX h2
                                (hprod_nn J (fun k => (h k) ^ 2)
                                  (fun k _ => pow_nonneg (le_of_lt (hh_pos k)) 2))
                                (mul_nonneg
                                  (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
                                  (Real.rpow_nonneg (le_of_lt (hh_pos a)) _))
                          _ = (2 : ℝ) ^ J.card * 2 *
                                ((h a) ^ (lam a) * ∏ k ∈ J, (h k) ^ (lam k)) := by
                              rw [mul_assoc]
                      rw [hpd_zero] at hc
                      exact le_trans hc hb
                    · exact statopia_math_node_2008946365_d5697da8 d hd s hs f hfB h hh_pos hh_le_one J a ha lam y hy hadm hlampos (hle a (by simp)) hnnJ (fun k hk => hle k (Finset.mem_insert_of_mem hk)) hsum (not_le.mp hs2) hfit
  exact hmain S kappa x0 hx0cube (fun k _ => ⟨hx0_lower k, hx0_upper k⟩)
    hkappa_nonneg hkappa_le_two hkappa_sum
  /- @proof-region region.target-node.session.ef03c3886f2c0ffc end -/

end
end Statlib.Imported

