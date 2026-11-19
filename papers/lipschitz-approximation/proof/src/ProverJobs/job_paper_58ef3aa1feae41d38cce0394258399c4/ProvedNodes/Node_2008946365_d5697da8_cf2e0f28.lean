import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1292355002_04a03b6e_3f619276
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_16189745_ccd8f089_cb254987
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3571109950_130d18c5_2da7cead
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3655743918_86fb9717_9c3358a6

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
theorem statopia_math_node_2008946365_d5697da8 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (h : Fin d → ℝ) (hh_pos : ∀ k : Fin d, 0 < h k) (hh_le_one : ∀ k : Fin d, h k ≤ 1)
    (J : Finset (Fin d)) (a : Fin d) (ha : a ∉ J) (lam : Fin d → ℝ)
    (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hadm : ∀ k ∈ insert a J, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2)
    (hlam_pos : 0 < lam a) (hlam_le : lam a ≤ 2)
    (hnn : ∀ k ∈ J, 0 ≤ lam k) (hle : ∀ k ∈ J, lam k ≤ 2)
    (hsum : (∑ k ∈ insert a J, lam k) ≤ s)
    (h2s : 2 < s)
    (htight : ¬ (lam a < 2 ∧ lam a < s - 2 * (J.card : ℝ))),
    |∑ nu ∈ (Finset.univ.filter
        (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert a J → nu j = DiffSign.zero)),
      (∏ k : Fin d, if k ∈ insert a J then DiffSign.weight (nu k) else (1 : ℝ)) *
        f (fun k : Fin d => y k + (match nu k with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
    ≤ (2 : ℝ) ^ (insert a J).card * ∏ k ∈ insert a J, (h k) ^ (lam k) := by
  /- @proof-region region.target-node.session.217bfce7d37d78b9 begin -/
  intro d hd s hs f hf h hh_pos hh_le_one J a ha lam y hy hadm hlam_pos hlam_le hnn hle hsum h2s htight
  obtain ⟨hP1, hP2, hP3⟩ := hf
  let eps : DiffSign → ℝ := fun t =>
    match t with
    | DiffSign.neg => (-1 : ℝ)
    | DiffSign.zero => (0 : ℝ)
    | DiffSign.pos => (1 : ℝ)
  let term : Finset (Fin d) → (Fin d → ℝ) → (Fin d → DiffSign) → ℝ := fun U z nu =>
    (∏ k : Fin d, if k ∈ U then DiffSign.weight (nu k) else (1 : ℝ)) *
      f (fun k : Fin d => z k + eps (nu k) * (h k / 2))
  let Fib : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun U z =>
    ∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)),
      term U z nu
  change |Fib (insert a J) y| ≤ (2 : ℝ) ^ (insert a J).card * ∏ k ∈ insert a J, (h k) ^ (lam k)
  have hrpow_nonneg : ∀ (x : ℝ), 0 < x → ∀ y : ℝ, 0 ≤ x ^ y := by
    intro x hx y
    have h := Real.rpow_add hx (y / 2) (y / 2)
    rw [show y / 2 + y / 2 = y from by ring] at h
    rw [h]
    nlinarith [sq_nonneg (x ^ (y / 2))]
  have hpd : partialDeriv (fun _ : Fin d => 0) f = f := by
    have key0 : ∀ l : List (Fin d),
        List.flatten (List.map (fun k : Fin d => List.replicate ((fun _ : Fin d => 0) k) k) l) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih =>
          show List.flatten (List.map (fun k : Fin d => List.replicate ((fun _ : Fin d => 0) k) k) t) = []
          exact ih
    unfold partialDeriv dirList
    rw [key0]
    rfl
  have peel : ∀ (c : Fin d) (U : Finset (Fin d)), c ∈ U → ∀ z : Fin d → ℝ,
      Fib U z
        = DiffSign.weight DiffSign.neg *
            Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)
          + DiffSign.weight DiffSign.zero *
            Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k)
          + DiffSign.weight DiffSign.pos *
            Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k) := by
    intro c U hc z
    have hterm : ∀ (t : DiffSign) (nu' : Fin d → DiffSign),
        (∀ j : Fin d, j ∉ U.erase c → nu' j = DiffSign.zero) →
        term U z (fun k => if k = c then t else nu' k)
          = DiffSign.weight t * term (U.erase c)
              (fun k => if k = c then z c + eps t * (h c / 2) else z k) nu' := by
      intro t nu' hnu'
      have hc0 : nu' c = DiffSign.zero := hnu' c (by simp)
      have h1 : term U z (fun k => if k = c then t else nu' k)
          = (∏ k : Fin d, if k ∈ U then DiffSign.weight ((fun k => if k = c then t else nu' k) k) else (1:ℝ)) *
            f (fun k : Fin d => z k + eps ((fun k => if k = c then t else nu' k) k) * (h k / 2)) := rfl
      have h2 : term (U.erase c) (fun k => if k = c then z c + eps t * (h c / 2) else z k) nu'
          = (∏ k : Fin d, if k ∈ U.erase c then DiffSign.weight (nu' k) else (1:ℝ)) *
            f (fun k : Fin d =>
              (if k = c then z c + eps t * (h c / 2) else z k) + eps (nu' k) * (h k / 2)) := rfl
      have hprod : (∏ k : Fin d, if k ∈ U then DiffSign.weight ((fun k => if k = c then t else nu' k) k) else (1:ℝ))
          = DiffSign.weight t * ∏ k : Fin d, if k ∈ U.erase c then DiffSign.weight (nu' k) else (1:ℝ) := by
        rw [← Finset.mul_prod_erase (Finset.univ)
          (fun k : Fin d => if k ∈ U then DiffSign.weight ((fun k => if k = c then t else nu' k) k) else (1:ℝ))
          (Finset.mem_univ c)]
        congr 1
        · rw [if_pos hc]
          simp
        · rw [← Finset.mul_prod_erase (Finset.univ)
            (fun k : Fin d => if k ∈ U.erase c then DiffSign.weight (nu' k) else (1:ℝ)) (Finset.mem_univ c)]
          rw [if_neg (by simp : c ∉ U.erase c), one_mul]
          refine Finset.prod_congr rfl ?_
          intro k hk
          obtain ⟨hkc, -⟩ := Finset.mem_erase.mp hk
          have hif : (fun j : Fin d => if j = c then t else nu' j) k = nu' k := by simp [hkc]
          rw [hif]
          by_cases hkU : k ∈ U
          · rw [if_pos hkU, if_pos (Finset.mem_erase.mpr ⟨hkc, hkU⟩)]
          · rw [if_neg hkU, if_neg (by simp [Finset.mem_erase, hkc, hkU])]
      have harg : (fun k : Fin d => z k + eps ((fun k => if k = c then t else nu' k) k) * (h k / 2))
          = (fun k : Fin d =>
              (if k = c then z c + eps t * (h c / 2) else z k) + eps (nu' k) * (h k / 2)) := by
        funext k
        by_cases hkc : k = c
        · have hnk : nu' k = DiffSign.zero := by rw [hkc]; exact hc0
          have hb : (fun j : Fin d => if j = c then t else nu' j) k = t := by simp [hkc]
          have he0 : eps DiffSign.zero = (0:ℝ) := rfl
          rw [hb, hnk, he0, hkc, if_pos rfl]
          ring
        · have hif : (fun j : Fin d => if j = c then t else nu' j) k = nu' k := by simp [hkc]
          rw [hif, if_neg hkc]
      rw [h1, h2, hprod, harg]
      ring
    have hFibU : Fib U z = ∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)), term U z nu := rfl
    have hFibU' : ∀ zz : Fin d → ℝ, Fib (U.erase c) zz
        = ∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U.erase c → nu j = DiffSign.zero)), term (U.erase c) zz nu := fun zz => rfl
    have hth : ∀ t : DiffSign,
        (∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = t), term U z nu)
          = DiffSign.weight t * Fib (U.erase c) (fun k => if k = c then z c + eps t * (h c / 2) else z k) := by
      intro t
      have hinj : Set.InjOn (fun nu' : Fin d → DiffSign => fun k => if k = c then t else nu' k)
          ↑(Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U.erase c → nu j = DiffSign.zero)) := by
        intro x hx y hy hxy
        have hxc : x c = DiffSign.zero := (Finset.mem_filter.mp hx).2 c (by simp)
        have hyc : y c = DiffSign.zero := (Finset.mem_filter.mp hy).2 c (by simp)
        funext k
        by_cases hkc : k = c
        · rw [hkc, hxc, hyc]
        · have h1 := congrFun hxy k
          simpa [hkc] using h1
      have himg : (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = t)
          = (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U.erase c → nu j = DiffSign.zero)).image (fun nu' => fun k => if k = c then t else nu' k) := by
        ext nu
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hP, hval⟩
          refine ⟨fun k => if k = c then DiffSign.zero else nu k, ?_, ?_⟩
          · intro j hj
            by_cases hjc : j = c
            · rw [hjc]; simp
            · have hjU : j ∉ U := fun h => hj (Finset.mem_erase.mpr ⟨hjc, h⟩)
              simp [hjc, hP j hjU]
          · funext k
            by_cases hkc : k = c
            · rw [hkc]
              simp [hval]
            · simp [hkc]
        · rintro ⟨nu', hP', hval'⟩
          refine ⟨?_, ?_⟩
          · intro j hj
            have hjc : j ≠ c := fun h => hj (h ▸ hc)
            have h0 : nu' j = DiffSign.zero := hP' j (by simp [Finset.mem_erase, hjc, hj])
            rw [← hval']
            simp [hjc, h0]
          · rw [← hval']
            simp
      rw [himg, Finset.sum_image (f := fun nu => term U z nu) hinj]
      rw [hFibU' (fun k => if k = c then z c + eps t * (h c / 2) else z k)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro nu' hnu'
      exact hterm t nu' (Finset.mem_filter.mp hnu').2
    have hunion : (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero))
        = (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.neg)
          ∪ ((Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.zero)
            ∪ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.pos)) := by
      ext nu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases hx : nu c with _ | _ | _
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr (Or.inl ⟨h, rfl⟩)
        · exact Or.inr (Or.inr ⟨h, rfl⟩)
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact h
        · exact h
    have hdj1 : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.neg))
        ((Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.zero)
          ∪ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.pos)) := by
      rw [Finset.disjoint_left]
      intro nu h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h1.2] at h2
        exact absurd h2 (by decide)
      · rw [h1.2] at h2
        exact absurd h2 (by decide)
    have hdj2 : Disjoint ((Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.zero))
        ((Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)).filter (fun nu => nu c = DiffSign.pos)) := by
      rw [Finset.disjoint_left]
      intro nu h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.2] at h2
      exact absurd h2.2 (by decide)
    rw [hFibU, hunion, Finset.sum_union hdj1, Finset.sum_union hdj2,
      hth DiffSign.neg, hth DiffSign.zero, hth DiffSign.pos]
    ring
  have ext : ∀ (U : Finset (Fin d)) (ell : Fin d) (q : ℝ) (lam' : Fin d → ℝ) (z : Fin d → ℝ),
      ell ∈ U → lam' ell = q → (∀ k ∈ U, k ≠ ell → lam' k = 2) →
      z ∈ unitCube d → 0 < q → q < 2 → 2 * ((U.erase ell).card : ℝ) + q < s →
      (∀ k ∈ U, h k / 2 ≤ z k ∧ z k ≤ 1 - h k / 2) →
      |Fib U z| ≤ (2 : ℝ) ^ U.card * ∏ k ∈ U, (h k) ^ (lam' k) := by
    intro U ell q lam' z hellU hell htwo hz hq0 hq2 hbudget hadmz
    have hT : insert ell (U.erase ell) = U := Finset.insert_erase hellU
    have hellT : ell ∉ U.erase ell := by simp
    have hbudget0 : (∑ j : Fin d, (((fun _ : Fin d => 0) j : ℕ) : ℝ)) + 2 * ((U.erase ell).card : ℝ) + q < s := by
      have hzero : (∑ j : Fin d, (((fun _ : Fin d => 0) j : ℕ) : ℝ)) = 0 := by simp
      rw [hzero]
      linarith
    have hadm0 : ∀ k ∈ insert ell (U.erase ell), h k / 2 ≤ z k ∧ z k ≤ 1 - h k / 2 := by
      intro k hk
      rw [hT] at hk
      exact hadmz k hk
    have hdep := statopia_math_node_3571109950_130d18c5 d hd s hs f ⟨hP1, hP2, hP3⟩ h hh_pos hh_le_one
      (fun _ : Fin d => 0) (U.erase ell) ell q hellT hq0 hq2 hbudget0 z hz hadm0
    rw [hpd, hT] at hdep
    have hprod : (∏ k ∈ U, (h k) ^ (lam' k))
        = (h ell) ^ q * ∏ k ∈ U.erase ell, (h k) ^ 2 := by
      rw [← Finset.mul_prod_erase U (fun k => (h k) ^ (lam' k)) hellU, hell]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro k hk
      obtain ⟨hkl, hkU⟩ := Finset.mem_erase.mp hk
      rw [htwo k hkU hkl]
      simpa using Real.rpow_natCast (h k) 2
    rw [hprod]
    refine le_trans hdep ?_
    have hP : (0:ℝ) ≤ ∏ k ∈ U.erase ell, (h k) ^ 2 :=
      Finset.prod_nonneg (fun k _ => sq_nonneg (h k))
    have hhq_nn : (0:ℝ) ≤ (h ell) ^ q := hrpow_nonneg _ (hh_pos ell) q
    have hnum : (h ell / 2) ^ q = (h ell) ^ q * (1/2:ℝ) ^ q := by
      rw [show h ell / 2 = h ell * (1/2) by ring,
        Real.mul_rpow (le_of_lt (hh_pos ell)) (by norm_num : (0:ℝ) ≤ 1/2)]
    have h8 : (1/8:ℝ) ^ (U.erase ell).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hhalf1 : (1/2:ℝ) ^ q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (le_of_lt hq0)
    have hstep : (1/8:ℝ) ^ (U.erase ell).card * (h ell / 2) ^ q ≤ (h ell) ^ q := by
      rw [hnum]
      have h1 : (1/8:ℝ) ^ (U.erase ell).card * (1/2:ℝ) ^ q ≤ 1 := by
        have hp : (0:ℝ) ≤ (1/8:ℝ) ^ (U.erase ell).card := pow_nonneg (by norm_num) _
        nlinarith [h8, hhalf1, hp]
      calc (1/8:ℝ) ^ (U.erase ell).card * ((h ell) ^ q * (1/2:ℝ) ^ q)
          = ((1/8:ℝ) ^ (U.erase ell).card * (1/2:ℝ) ^ q) * (h ell) ^ q := by ring
        _ ≤ 1 * (h ell) ^ q := mul_le_mul_of_nonneg_right h1 hhq_nn
        _ = (h ell) ^ q := one_mul _
    have hone : (1:ℝ) ≤ (2:ℝ) ^ U.card := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    calc (1/8:ℝ) ^ (U.erase ell).card * (h ell / 2) ^ q * ∏ k ∈ U.erase ell, (h k) ^ 2
        ≤ (h ell) ^ q * ∏ k ∈ U.erase ell, (h k) ^ 2 := mul_le_mul_of_nonneg_right hstep hP
      _ = 1 * ((h ell) ^ q * ∏ k ∈ U.erase ell, (h k) ^ 2) := by ring
      _ ≤ (2:ℝ) ^ U.card * ((h ell) ^ q * ∏ k ∈ U.erase ell, (h k) ^ 2) :=
          mul_le_mul_of_nonneg_right hone (mul_nonneg hhq_nn hP)
  have key : ∀ (m : ℕ) (U : Finset (Fin d)) (lam' : Fin d → ℝ) (z : Fin d → ℝ),
      (∃ k ∈ U, 0 < lam' k) →
      (∀ k ∈ U, 0 ≤ lam' k ∧ lam' k ≤ 2) →
      (∑ k ∈ U, lam' k) ≤ s →
      z ∈ unitCube d →
      (∀ k ∈ U, h k / 2 ≤ z k ∧ z k ≤ 1 - h k / 2) →
      U.card + (U.filter (fun k => 0 < lam' k ∧ lam' k < 2)).card ≤ m →
      |Fib U z| ≤ (2 : ℝ) ^ U.card * ∏ k ∈ U, (h k) ^ (lam' k) := by
    intro m
    induction m with
    | zero =>
        intro U lam' z hex hb hlt hz hmarg hcard
        obtain ⟨k, hkU, -⟩ := hex
        have hc0 : U.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hc0] at hkU
        exact absurd hkU (Finset.notMem_empty k)
    | succ m ih =>
        intro U lam' z hex hb hlt hz hmarg hcard
        by_cases hzero : ∃ c ∈ U, lam' c = 0
        · obtain ⟨c, hcU, hc0⟩ := hzero
          have hce : c ∉ U.erase c := by simp
          have hmemU : ∀ k ∈ U.erase c, k ∈ U := fun k hk => (Finset.mem_erase.mp hk).2
          have hneU : ∀ k ∈ U.erase c, k ≠ c := fun k hk => (Finset.mem_erase.mp hk).1
          have hsum_erase : (∑ k ∈ U.erase c, lam' k) = ∑ k ∈ U, lam' k := by
            have h1 : (∑ k ∈ insert c (U.erase c), lam' k) = lam' c + ∑ k ∈ U.erase c, lam' k :=
              Finset.sum_insert hce
            rw [Finset.insert_erase hcU, hc0, zero_add] at h1
            exact h1.symm
          have hlt' : (∑ k ∈ U.erase c, lam' k) ≤ s := by rw [hsum_erase]; exact hlt
          have hb' : ∀ k ∈ U.erase c, 0 ≤ lam' k ∧ lam' k ≤ 2 := fun k hk => hb k (hmemU k hk)
          have hex' : ∃ k ∈ U.erase c, 0 < lam' k := by
            obtain ⟨k, hkU, hkpos⟩ := hex
            refine ⟨k, Finset.mem_erase.mpr ⟨?_, hkU⟩, hkpos⟩
            rintro rfl
            rw [hc0] at hkpos
            exact lt_irrefl 0 hkpos
          have hcard' : (U.erase c).card
              + ((U.erase c).filter (fun k => 0 < lam' k ∧ lam' k < 2)).card ≤ m := by
            have h1 : (U.erase c).card = U.card - 1 := Finset.card_erase_of_mem hcU
            have h2 : ((U.erase c).filter (fun k => 0 < lam' k ∧ lam' k < 2)).card
                ≤ (U.filter (fun k => 0 < lam' k ∧ lam' k < 2)).card := by
              apply Finset.card_le_card
              intro k hk
              simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hmemU k hk.1, hk.2⟩
            have hUp : 1 ≤ U.card := Finset.card_pos.mpr ⟨c, hcU⟩
            omega
          have hbnd' : ∀ zz : Fin d → ℝ, zz ∈ unitCube d →
              (∀ k ∈ U.erase c, h k / 2 ≤ zz k ∧ zz k ≤ 1 - h k / 2) →
              |Fib (U.erase c) zz| ≤ (2:ℝ) ^ (U.erase c).card * ∏ k ∈ U.erase c, (h k) ^ (lam' k) :=
            fun zz hzz hadmzz => ih (U.erase c) lam' zz hex' hb' hlt' hzz hadmzz hcard'
          have hcubeT : ∀ t : DiffSign,
              (fun k => if k = c then z c + eps t * (h c / 2) else z k) ∈ unitCube d := by
            intro t k
            have hkey : (fun j : Fin d => if j = c then z c + eps t * (h c / 2) else z j) k
                = if k = c then z c + eps t * (h c / 2) else z k := rfl
            rw [hkey]
            by_cases hkc : k = c
            · rw [if_pos hkc]
              obtain ⟨hlo, hhi⟩ := hmarg c hcU
              rcases t with _ | _ | _
              · show (0:ℝ) ≤ z c + (-1) * (h c / 2) ∧ z c + (-1) * (h c / 2) ≤ 1
                constructor <;> nlinarith [hh_pos c]
              · show (0:ℝ) ≤ z c + (0:ℝ) * (h c / 2) ∧ z c + (0:ℝ) * (h c / 2) ≤ 1
                constructor <;> nlinarith [hh_pos c]
              · show (0:ℝ) ≤ z c + (1:ℝ) * (h c / 2) ∧ z c + (1:ℝ) * (h c / 2) ≤ 1
                constructor <;> nlinarith [hh_pos c]
            · rw [if_neg hkc]
              exact hz k
          have hadmT : ∀ t : DiffSign, ∀ k ∈ U.erase c,
              h k / 2 ≤ (fun k => if k = c then z c + eps t * (h c / 2) else z k) k ∧
                (fun k => if k = c then z c + eps t * (h c / 2) else z k) k ≤ 1 - h k / 2 := by
            intro t k hk
            have hkey : (fun j : Fin d => if j = c then z c + eps t * (h c / 2) else z j) k
                = if k = c then z c + eps t * (h c / 2) else z k := rfl
            rw [hkey, if_neg (hneU k hk)]
            exact hmarg k (hmemU k hk)
          have hX : ∀ t : DiffSign,
              |DiffSign.weight t * Fib (U.erase c) (fun k => if k = c then z c + eps t * (h c / 2) else z k)|
                ≤ |DiffSign.weight t| *
                  ((2:ℝ) ^ (U.erase c).card * ∏ k ∈ U.erase c, (h k) ^ (lam' k)) := by
            intro t
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hbnd' _ (hcubeT t) (hadmT t)) (abs_nonneg _)
          have hwneg : |DiffSign.weight DiffSign.neg| = (1/2:ℝ) := by
            show |(-(1/2) : ℝ)| = 1/2
            norm_num
          have hwzer : |DiffSign.weight DiffSign.zero| = (1:ℝ) := by
            show |(1:ℝ)| = 1
            norm_num
          have hwpos : |DiffSign.weight DiffSign.pos| = (1/2:ℝ) := by
            show |(-(1/2) : ℝ)| = 1/2
            norm_num
          have hprodU : (∏ k ∈ U, (h k) ^ (lam' k)) = ∏ k ∈ U.erase c, (h k) ^ (lam' k) := by
            rw [← Finset.mul_prod_erase U (fun k => (h k) ^ (lam' k)) hcU, hc0, Real.rpow_zero, one_mul]
          have hcardU : U.card = (U.erase c).card + 1 := by
            have h1 : (U.erase c).card = U.card - 1 := Finset.card_erase_of_mem hcU
            have h2 := Finset.card_pos.mpr ⟨c, hcU⟩
            omega
          rw [peel c U hcU z]
          have h1 := hX DiffSign.neg
          have h2 := hX DiffSign.zero
          have h3 := hX DiffSign.pos
          rw [hwneg] at h1
          rw [hwzer] at h2
          rw [hwpos] at h3
          have htri : |DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)
                + DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k)
                + DiffSign.weight DiffSign.pos * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k)|
              ≤ |DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)|
                + |DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k)|
                + |DiffSign.weight DiffSign.pos * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k)| := by
            have ha := abs_add_le
              (DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k))
              (DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k))
            have hb2 := abs_add_le
              (DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)
                + DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k))
              (DiffSign.weight DiffSign.pos * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k))
            linarith
          calc |DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)
                + DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k)
                + DiffSign.weight DiffSign.pos * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k)|
              ≤ |DiffSign.weight DiffSign.neg * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.neg * (h c / 2) else z k)|
                + |DiffSign.weight DiffSign.zero * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.zero * (h c / 2) else z k)|
                + |DiffSign.weight DiffSign.pos * Fib (U.erase c) (fun k => if k = c then z c + eps DiffSign.pos * (h c / 2) else z k)| := htri
            _ ≤ 2 * ((2:ℝ) ^ (U.erase c).card * ∏ k ∈ U.erase c, (h k) ^ (lam' k)) := by
                linarith
            _ = (2:ℝ) ^ U.card * ∏ k ∈ U, (h k) ^ (lam' k) := by
                rw [hprodU, hcardU, pow_succ]
                ring
        · have hpos : ∀ k ∈ U, 0 < lam' k := by
            intro k hk
            rcases lt_or_eq_of_le (hb k hk).1 with hlt0 | hlt0
            · exact hlt0
            · exact absurd hlt0.symm (fun hc => hzero ⟨k, hk, hc⟩)
          exact statopia_math_node_16189745_ccd8f089 d hd s hs f ⟨hP1, hP2, hP3⟩ h hh_pos hh_le_one
            U lam' z (fun k hk => ⟨hpos k hk, (hb k hk).2⟩) hlt hz hmarg
  have hmain : |Fib (insert a J) y| ≤ (2 : ℝ) ^ (insert a J).card * ∏ k ∈ insert a J, (h k) ^ (lam k) := by
    have hb0 : ∀ k ∈ insert a J, 0 ≤ lam k ∧ lam k ≤ 2 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkJ
      · exact ⟨le_of_lt hlam_pos, hlam_le⟩
      · exact ⟨hnn k hkJ, hle k hkJ⟩
    have hex0 : ∃ k ∈ insert a J, 0 < lam k := ⟨a, Finset.mem_insert_self a J, hlam_pos⟩
    exact key ((insert a J).card + ((insert a J).filter (fun k => 0 < lam k ∧ lam k < 2)).card)
      (insert a J) lam y hex0 hb0 hsum hy hadm le_rfl
  exact hmain
  /- @proof-region region.target-node.session.217bfce7d37d78b9 end -/

end
end Statlib.Imported

