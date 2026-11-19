import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3571109950_130d18c5_2da7cead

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
theorem statopia_math_node_16189745_ccd8f089 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (h : Fin d → ℝ) (hh_pos : ∀ k : Fin d, 0 < h k) (hh_le_one : ∀ k : Fin d, h k ≤ 1)
    (U : Finset (Fin d)) (lam : Fin d → ℝ) (z : Fin d → ℝ)
    (hlam : ∀ k ∈ U, 0 < lam k ∧ lam k ≤ 2)
    (hsum : (∑ k ∈ U, lam k) ≤ s)
    (hz : z ∈ unitCube d)
    (hmarg : ∀ k ∈ U, h k / 2 ≤ z k ∧ z k ≤ 1 - h k / 2),
    |∑ nu ∈ (Finset.univ.filter
        (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → nu j = DiffSign.zero)),
      (∏ k : Fin d, if k ∈ U then DiffSign.weight (nu k) else (1 : ℝ)) *
        f (fun k : Fin d => z k + (match nu k with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
    ≤ (2 : ℝ) ^ U.card * ∏ k ∈ U, (h k) ^ (lam k) := by
  /- @proof-region region.target-node.session.4136658320944ff0 begin -/
  intro d hd s hs f hf h hh_pos hh_le_one U lam z hlam hsum hz hmarg
  let eps : DiffSign → ℝ := fun σ => match σ with
    | DiffSign.neg => (-1 : ℝ)
    | DiffSign.zero => (0 : ℝ)
    | DiffSign.pos => (1 : ℝ)
  let Fib : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun W y =>
    ∑ nu ∈ (Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ W → nu j = DiffSign.zero)),
      (∏ k : Fin d, if k ∈ W then DiffSign.weight (nu k) else (1 : ℝ)) *
        f (fun k : Fin d => y k + eps (nu k) * (h k / 2))
  have hpd : partialDeriv (fun _ : Fin d => (0 : ℕ)) f = f := by
    have hdir : dirList (fun _ : Fin d => (0 : ℕ)) = [] := by
      simp [dirList]
    funext x
    simp [partialDeriv, hdir]
  have hf_le : ∀ y ∈ unitCube d, (|f y|) ≤ 1 := by
    intro y hy
    have h0 : (∑ k : Fin d, (fun _ : Fin d => (0 : ℕ)) k) ≤ holderOrder s := by simp
    have h1 : cubeSup d (partialDeriv (fun _ : Fin d => (0 : ℕ)) f) ≤ 1 := hf.2.1 _ h0
    rw [hpd] at h1
    have h2 : ENNReal.ofReal (|f y|) ≤ (1 : ENNReal) :=
      le_trans (le_iSup (fun x : ↥(unitCube d) => ENNReal.ofReal (|f (x : Fin d → ℝ)|)) ⟨y, hy⟩) h1
    have h3 : (ENNReal.ofReal (|f y|)).toReal ≤ ((1 : ENNReal)).toReal :=
      ENNReal.toReal_mono (by simp) h2
    simpa using h3
  have peel : ∀ (c : Fin d) (V : Finset (Fin d)) (y : Fin d → ℝ), c ∉ V →
      Fib (insert c V) y =
        ∑ σ : DiffSign, DiffSign.weight σ * Fib V (Function.update y c (y c + eps σ * (h c / 2))) := by
    intro c V y hcV
    classical
    let A : Finset (Fin d → DiffSign) :=
      Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ insert c V → nu j = DiffSign.zero)
    let B : Finset (Fin d → DiffSign) :=
      Finset.univ.filter (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ V → nu j = DiffSign.zero)
    let G : (Fin d → DiffSign) → ℝ := fun nu =>
      (∏ k : Fin d, if k ∈ insert c V then DiffSign.weight (nu k) else (1 : ℝ)) *
        f (fun k : Fin d => y k + eps (nu k) * (h k / 2))
    have hMA : ∀ nu : Fin d → DiffSign, nu ∈ A → Function.update nu c DiffSign.zero ∈ B := by
      intro nu hnu
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hnu ⊢
      intro j hjV
      by_cases hjc : j = c
      · subst hjc
        simp [Function.update]
      · have h1 : Function.update nu c DiffSign.zero j = nu j := by simp [Function.update, hjc]
        rw [h1]
        exact hnu j (by simp [hjc, hjV])
    have hMBσ : ∀ (σ : DiffSign) (nu' : Fin d → DiffSign), nu' ∈ B →
        Function.update nu' c σ ∈ A.filter (fun nu => nu c = σ) := by
      intro σ nu' hnu'
      have hnu'B : ∀ j : Fin d, j ∉ V → nu' j = DiffSign.zero := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnu'
        exact hnu'
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        have hjc : j ≠ c := by
          intro hjc'
          subst hjc'
          exact hj (Finset.mem_insert.mpr (Or.inl rfl))
        have h1 : Function.update nu' c σ j = nu' j := by simp [Function.update, hjc]
        rw [h1]
        exact hnu'B j (fun hV => hj (Finset.mem_insert_of_mem hV))
      · simp [Function.update]
    have hLσ : ∀ (σ : DiffSign) (nu : Fin d → DiffSign), nu ∈ A.filter (fun nu => nu c = σ) →
        Function.update (Function.update nu c DiffSign.zero) c σ = nu := by
      intro σ nu hnu
      have h1 : nu c = σ := (Finset.mem_filter.mp hnu).2
      funext k
      by_cases hk : k = c
      · subst hk
        simp [Function.update, h1]
      · simp [Function.update, hk]
    have hRσ : ∀ (σ : DiffSign) (nu' : Fin d → DiffSign), nu' ∈ B →
        Function.update (Function.update nu' c σ) c DiffSign.zero = nu' := by
      intro σ nu' hnu'
      have hnu'B : ∀ j : Fin d, j ∉ V → nu' j = DiffSign.zero := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnu'
        exact hnu'
      have hcz : nu' c = DiffSign.zero := hnu'B c hcV
      funext k
      by_cases hk : k = c
      · subst hk
        simp [Function.update, hcz]
      · simp [Function.update, hk]
    have hU : insert c (Finset.univ.erase c) = (Finset.univ : Finset (Fin d)) :=
      Finset.insert_erase (Finset.mem_univ c)
    have hnc' : c ∉ Finset.univ.erase c := by simp
    have step3 : ∀ (σ : DiffSign) (nu' : Fin d → DiffSign), nu' ∈ B →
        G (Function.update nu' c σ) =
          DiffSign.weight σ * ((∏ k : Fin d, if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ)) *
            f (fun k : Fin d => Function.update y c (y c + eps σ * (h c / 2)) k + eps (nu' k) * (h k / 2))) := by
      intro σ nu' hnu'
      have hnu'B : ∀ j : Fin d, j ∉ V → nu' j = DiffSign.zero := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnu'
        exact hnu'
      have hnc : nu' c = DiffSign.zero := hnu'B c hcV
      have hfarg : (fun k : Fin d => y k + eps (Function.update nu' c σ k) * (h k / 2))
          = (fun k : Fin d => Function.update y c (y c + eps σ * (h c / 2)) k + eps (nu' k) * (h k / 2)) := by
        funext k
        by_cases hk : k = c
        · subst hk
          simp [Function.update, eps, hnc]
        · simp [Function.update, hk]
      have hφc : (if c ∈ insert c V then DiffSign.weight (Function.update nu' c σ c) else (1 : ℝ)) =
          DiffSign.weight σ := by
        simp [Function.update]
      have hψc : (if c ∈ V then DiffSign.weight (nu' c) else (1 : ℝ)) = 1 := by simp [hcV]
      have e3 : (∏ k ∈ Finset.univ.erase c,
            (if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ)))
          = ∏ k ∈ Finset.univ.erase c, (if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ)) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
        simp [Function.update, hkc]
      have e2' : (∏ k : Fin d, if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ))
          = ∏ k ∈ Finset.univ.erase c, (if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ)) := by
        conv_lhs => rw [← hU]
        rw [Finset.prod_insert hnc', hψc, one_mul]
      have hprod : (∏ k : Fin d, if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ))
          = DiffSign.weight σ * ∏ k : Fin d, if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ) := by
        have e1 : (∏ k : Fin d, if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ))
            = (if c ∈ insert c V then DiffSign.weight (Function.update nu' c σ c) else (1 : ℝ)) *
              ∏ k ∈ Finset.univ.erase c,
                (if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ)) := by
          conv_lhs => rw [← hU]
          rw [Finset.prod_insert hnc']
        calc (∏ k : Fin d, if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ))
            = (if c ∈ insert c V then DiffSign.weight (Function.update nu' c σ c) else (1 : ℝ)) *
                ∏ k ∈ Finset.univ.erase c,
                  (if k ∈ insert c V then DiffSign.weight (Function.update nu' c σ k) else (1 : ℝ)) := e1
          _ = DiffSign.weight σ *
                ∏ k ∈ Finset.univ.erase c, (if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ)) := by
              rw [hφc, e3]
          _ = DiffSign.weight σ * ∏ k : Fin d, if k ∈ V then DiffSign.weight (nu' k) else (1 : ℝ) := by
              rw [e2']
      simp only [G]
      rw [hprod, hfarg]
      ring
    have hfib_split : ∑ nu ∈ A, G nu
        = ∑ σ : DiffSign, ∑ nu ∈ A.filter (fun nu => nu c = σ), G nu := by
      have h := Finset.sum_fiberwise A (fun nu : Fin d → DiffSign => nu c) G
      exact h.symm
    have hσ : ∀ σ : DiffSign, ∑ nu ∈ A.filter (fun nu => nu c = σ), G nu
        = ∑ nu' ∈ B, G (Function.update nu' c σ) := by
      intro σ
      refine Finset.sum_nbij' (fun nu : Fin d → DiffSign => Function.update nu c DiffSign.zero)
        (fun nu' : Fin d → DiffSign => Function.update nu' c σ) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        exact hMA a (Finset.mem_filter.mp ha).1
      · intro a ha
        exact hMBσ σ a ha
      · intro a ha
        exact hLσ σ a ha
      · intro a ha
        exact hRσ σ a ha
      · intro a ha
        show G a = G (Function.update (Function.update a c DiffSign.zero) c σ)
        rw [hLσ σ a ha]
    have step4 : ∑ σ : DiffSign, ∑ nu' ∈ B, G (Function.update nu' c σ)
        = ∑ σ : DiffSign, DiffSign.weight σ * Fib V (Function.update y c (y c + eps σ * (h c / 2))) := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      simp only [Fib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro nu' hnu'
      rw [step3 σ nu' hnu']
    calc Fib (insert c V) y = ∑ nu ∈ A, G nu := rfl
      _ = ∑ σ : DiffSign, ∑ nu ∈ A.filter (fun nu => nu c = σ), G nu := hfib_split
      _ = ∑ σ : DiffSign, ∑ nu' ∈ B, G (Function.update nu' c σ) :=
            Finset.sum_congr rfl (fun σ _ => hσ σ)
      _ = ∑ σ : DiffSign, DiffSign.weight σ * Fib V (Function.update y c (y c + eps σ * (h c / 2))) := step4
  have extreme : ∀ (W : Finset (Fin d)) (ell : Fin d) (q : ℝ) (y : Fin d → ℝ),
      ell ∈ W → 0 < q → q < 2 → 2 * ((W.erase ell).card : ℝ) + q < s →
      y ∈ unitCube d → (∀ k ∈ W, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2) →
      |Fib W y| ≤ ((1 / 8 : ℝ) ^ (W.erase ell).card) * (h ell / 2) ^ q * ∏ k ∈ W.erase ell, (h k) ^ 2 := by
    intro W ell q y hell hq0 hq2 hbudget hy hadm
    have hins : insert ell (W.erase ell) = W := Finset.insert_erase hell
    have hmain := statopia_math_node_3571109950_130d18c5 d hd s hs f hf h hh_pos hh_le_one
      (fun _ : Fin d => (0 : ℕ)) (W.erase ell) ell q (by simp) hq0 hq2
      (by simpa using hbudget) y hy (by rw [hins]; exact hadm)
    rw [hins, hpd] at hmain
    exact hmain
  have rpow_limit : ∀ (x C X L : ℝ), 0 < x → x ≤ 1 → 0 ≤ C → 0 < L →
      (∀ q : ℝ, 0 < q → q < L → X ≤ C * x ^ q) → X ≤ C * x ^ L := by
    intro x C X L hx0 hx1 hC hL hb
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · have h0 := hb (L / 2) (by linarith) (by linarith)
      have hC0' : C = 0 := hC0.symm
      rw [hC0'] at h0 ⊢
      simpa using h0
    · by_contra hcon
      rw [not_le] at hcon
      have h3 : ContinuousAt (fun q : ℝ => x ^ q) L :=
        (Real.continuousAt_rpow (x, L) (Or.inl (ne_of_gt hx0))).comp
          (by fun_prop : ContinuousAt (fun t : ℝ => (x, t)) L)
      have hd : 0 < (X - C * x ^ L) / C := div_pos (by linarith) hCpos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h3 ((X - C * x ^ L) / C) hd
      have hmin0 : 0 < min δ L := lt_min hδ hL
      have hminL : min δ L ≤ L := min_le_right _ _
      have hminδ : min δ L ≤ δ := min_le_left _ _
      have hq0 : 0 < L - min δ L / 2 := by linarith
      have hqL : L - min δ L / 2 < L := by linarith
      have hqdist : dist (L - min δ L / 2) L < δ := by
        rw [Real.dist_eq, show L - min δ L / 2 - L = -(min δ L / 2) by ring, abs_neg,
          abs_of_pos (by linarith : (0 : ℝ) < min δ L / 2)]
        linarith
      have hlt : dist (x ^ (L - min δ L / 2)) (x ^ L) < (X - C * x ^ L) / C := hball hqdist
      rw [Real.dist_eq] at hlt
      have hlt2 : x ^ (L - min δ L / 2) < x ^ L + (X - C * x ^ L) / C := by
        have h4 := (abs_lt.mp hlt).2
        linarith
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hmul : C * ((X - C * x ^ L) / C) = X - C * x ^ L := by
        field_simp
      have hcx : C * x ^ (L - min δ L / 2) < X := by
        have h1 : C * x ^ (L - min δ L / 2) < C * (x ^ L + (X - C * x ^ L) / C) :=
          mul_lt_mul_of_pos_left hlt2 hCpos
        have h2 : C * (x ^ L + (X - C * x ^ L) / C) = X := by
          rw [mul_add, hmul]
          ring
        linarith
      exact absurd (hb _ hq0 hqL) (not_le.mpr hcx)
  have key : ∀ (m : ℕ), ∀ (W : Finset (Fin d)) (mu : Fin d → ℝ) (y : Fin d → ℝ),
      (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card + (d + 1) * W.card = m →
      (∀ k ∈ W, 0 ≤ mu k) → (∀ k ∈ W, mu k ≤ 2) →
      (∑ k ∈ W, mu k) < s → y ∈ unitCube d →
      (∀ k ∈ W, h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2) →
      |Fib W y| ≤ (2 : ℝ) ^ W.card * ∏ k ∈ W, (h k) ^ (mu k) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro W mu y hm h0 h2 hsum hy hadm
      classical
      by_cases hW : W = ∅
      · subst hW
        have hFib0 : Fib ∅ y = f y := by
          simp only [Fib]
          have h1 : (Finset.univ.filter
              (fun nu : Fin d → DiffSign => ∀ j : Fin d, j ∉ (∅ : Finset (Fin d)) → nu j = DiffSign.zero))
              = {fun _ => DiffSign.zero} := by
            ext nu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hnu
              funext j
              exact hnu j (by simp)
            · intro hnu j _
              rw [hnu]
          rw [h1]
          simp [eps]
        rw [hFib0]
        simpa using hf_le y hy
      · have hne : W.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          exact hW
        obtain ⟨ell, hell⟩ := hne
        by_cases hzero : ∃ c ∈ W, mu c = 0
        · obtain ⟨c, hcW, hc0⟩ := hzero
          have hpeel := peel c (W.erase c) y (Finset.notMem_erase c W)
          rw [Finset.insert_erase hcW] at hpeel
          have hcard1 : (W.erase c).card + 1 = W.card := Finset.card_erase_add_one hcW
          have hJeq : ((W.erase c).filter (fun k => 0 < mu k ∧ mu k < 2)).card
              = (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card := by
            congr 1
            ext k
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨-, hkW⟩, hp⟩
              exact ⟨hkW, hp⟩
            · rintro ⟨hkW, hp⟩
              refine ⟨⟨?_, hkW⟩, hp⟩
              rintro rfl
              exact absurd hp.1 (by rw [hc0]; norm_num)
          have hlt : ((W.erase c).filter (fun k => 0 < mu k ∧ mu k < 2)).card
              + (d + 1) * (W.erase c).card < m := by
            have hstep : (d + 1) * W.card = (d + 1) * (W.erase c).card + (d + 1) := by
              rw [← hcard1]
              ring
            rw [← hm, hJeq, hstep]
            omega
          have hb : ∀ σ : DiffSign,
              |Fib (W.erase c) (Function.update y c (y c + eps σ * (h c / 2)))| ≤
                (2 : ℝ) ^ (W.erase c).card * ∏ k ∈ W.erase c, (h k) ^ (mu k) := by
            intro σ
            refine ih _ hlt (W.erase c) mu _ rfl ?_ ?_ ?_ ?_ ?_
            · intro k hk
              exact h0 k (Finset.mem_of_mem_erase hk)
            · intro k hk
              exact h2 k (Finset.mem_of_mem_erase hk)
            · have h1 : (∑ k ∈ W.erase c, mu k) ≤ ∑ k ∈ W, mu k :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset c W)
                  (fun k hkW _ => h0 k hkW)
              linarith
            · intro k
              by_cases hkc : k = c
              · subst hkc
                have hzn : h k / 2 ≤ y k ∧ y k ≤ 1 - h k / 2 := hadm k hcW
                have hkpos : 0 < h k := hh_pos k
                have hself : Function.update y k (y k + eps σ * (h k / 2)) k
                    = y k + eps σ * (h k / 2) := by simp [Function.update]
                rw [hself]
                rcases σ with _ | _ | _
                · simp only [eps, Set.mem_Icc]
                  constructor <;> linarith [hzn.1, hzn.2, hkpos]
                · simp only [eps, Set.mem_Icc]
                  constructor <;> linarith [hzn.1, hzn.2, hkpos]
                · simp only [eps, Set.mem_Icc]
                  constructor <;> linarith [hzn.1, hzn.2, hkpos]
              · have h1 : Function.update y c (y c + eps σ * (h c / 2)) k = y k := by
                  simp [Function.update, hkc]
                rw [h1]
                exact hy k
            · intro k hk
              have hkc : k ≠ c := Finset.ne_of_mem_erase hk
              have h1 : Function.update y c (y c + eps σ * (h c / 2)) k = y k := by
                simp [Function.update, hkc]
              rw [h1]
              exact hadm k (Finset.mem_of_mem_erase hk)
          have hsumabs : ∑ σ : DiffSign, |DiffSign.weight σ| = 2 := by
            have huniv : (Finset.univ : Finset DiffSign) = {DiffSign.neg, DiffSign.zero, DiffSign.pos} := by
              decide
            rw [huniv]
            simp [DiffSign.weight]
            norm_num
          have hfin : |Fib W y| ≤ 2 * ((2 : ℝ) ^ (W.erase c).card * ∏ k ∈ W.erase c, (h k) ^ (mu k)) := by
            have h1 : |Fib W y| ≤ ∑ σ : DiffSign, |DiffSign.weight σ| *
                ((2 : ℝ) ^ (W.erase c).card * ∏ k ∈ W.erase c, (h k) ^ (mu k)) := by
              rw [hpeel]
              refine le_trans (Finset.abs_sum_le_sum_abs (fun σ : DiffSign => DiffSign.weight σ *
                Fib (W.erase c) (Function.update y c (y c + eps σ * (h c / 2)))) Finset.univ) ?_
              apply Finset.sum_le_sum
              intro σ _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hb σ) (abs_nonneg _)
            rw [← Finset.sum_mul, hsumabs] at h1
            exact h1
          have hPeq : ∏ k ∈ W, (h k) ^ (mu k) = ∏ k ∈ W.erase c, (h k) ^ (mu k) := by
            have h1 : (h c) ^ (mu c) * ∏ k ∈ W.erase c, (h k) ^ (mu k)
                = ∏ k ∈ W, (h k) ^ (mu k) :=
              Finset.mul_prod_erase W (fun k => (h k) ^ (mu k)) hcW
            have hz0 : (h c) ^ (mu c) = 1 := by
              rw [hc0]
              simp
            rw [hz0, one_mul] at h1
            exact h1.symm
          have h2pow : (2 : ℝ) ^ W.card = 2 * (2 : ℝ) ^ (W.erase c).card := by
            rw [← hcard1, pow_succ]
            ring
          rw [h2pow, hPeq, mul_assoc]
          exact hfin
        · push_neg at hzero
          have hpos : ∀ k ∈ W, 0 < mu k := fun k hk => lt_of_le_of_ne (h0 k hk) (Ne.symm (hzero k hk))
          by_cases hI : (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card ≤ 1
          · have hex : ∃ e ∈ W, ∀ k ∈ W, k ≠ e → mu k = 2 := by
              by_cases hJ0 : (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card = 0
              · have hJe : W.filter (fun k => 0 < mu k ∧ mu k < 2) = ∅ := Finset.card_eq_zero.mp hJ0
                refine ⟨ell, hell, ?_⟩
                intro k hk _
                have hnot : ¬ (0 < mu k ∧ mu k < 2) := by
                  intro hp
                  have hmem : k ∈ W.filter (fun k => 0 < mu k ∧ mu k < 2) :=
                    Finset.mem_filter.mpr ⟨hk, hp⟩
                  rw [hJe] at hmem
                  exact absurd hmem (by simp)
                have hge : 2 ≤ mu k := by
                  by_contra hlt
                  exact hnot ⟨hpos k hk, lt_of_not_ge hlt⟩
                linarith [h2 k hk]
              · have hJ1 : (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card = 1 := by omega
                obtain ⟨e, he⟩ := Finset.card_eq_one.mp hJ1
                refine ⟨e, ?_, ?_⟩
                · have hmem : e ∈ W.filter (fun k => 0 < mu k ∧ mu k < 2) := by
                    rw [he]
                    exact Finset.mem_singleton_self e
                  exact (Finset.mem_filter.mp hmem).1
                · intro k hk hkne
                  have hnot : ¬ (0 < mu k ∧ mu k < 2) := by
                    intro hp
                    have hmem : k ∈ W.filter (fun k => 0 < mu k ∧ mu k < 2) :=
                      Finset.mem_filter.mpr ⟨hk, hp⟩
                    rw [he, Finset.mem_singleton] at hmem
                    exact hkne hmem
                  have hge : 2 ≤ mu k := by
                    by_contra hlt
                    exact hnot ⟨hpos k hk, lt_of_not_ge hlt⟩
                  linarith [h2 k hk]
            obtain ⟨e, heW, he2⟩ := hex
            have hbudget : ∀ q : ℝ, 0 < q → q < mu e → 2 * ((W.erase e).card : ℝ) + q < s := by
              intro q hq0 hqe
              have hsum2 : (∑ k ∈ W.erase e, mu k) = 2 * ((W.erase e).card : ℝ) := by
                have hpt : ∀ k ∈ W.erase e, mu k = 2 := fun k hk =>
                  he2 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
                calc (∑ k ∈ W.erase e, mu k) = ∑ k ∈ W.erase e, (2 : ℝ) := Finset.sum_congr rfl hpt
                  _ = ((W.erase e).card : ℝ) * 2 := by simp
                  _ = 2 * ((W.erase e).card : ℝ) := by ring
              have hsplit : (∑ k ∈ W, mu k) = mu e + ∑ k ∈ W.erase e, mu k := by
                conv_lhs => rw [← Finset.insert_erase heW]
                rw [Finset.sum_insert (Finset.notMem_erase e W)]
              linarith
            have hx0 : 0 < h e / 2 := by linarith [hh_pos e]
            have hx1 : h e / 2 ≤ 1 := by linarith [hh_pos e, hh_le_one e]
            have hC0 : 0 ≤ ((1 / 8 : ℝ) ^ (W.erase e).card) * ∏ k ∈ W.erase e, (h k) ^ 2 := by
              apply mul_nonneg (by positivity)
              exact Finset.prod_nonneg (fun k hk => by positivity)
            have hepos : 0 < mu e := hpos e heW
            have hbound_q : ∀ q : ℝ, 0 < q → q < mu e →
                |Fib W y| ≤ (((1 / 8 : ℝ) ^ (W.erase e).card) *
                  ∏ k ∈ W.erase e, (h k) ^ 2) * (h e / 2) ^ q := by
              intro q hq0 hqH
              have hq2 : q < 2 := by linarith [h2 e heW]
              have hb := extreme W e q y heW hq0 hq2 (hbudget q hq0 hqH) hy hadm
              calc |Fib W y| ≤ ((1 / 8 : ℝ) ^ (W.erase e).card) * (h e / 2) ^ q *
                    ∏ k ∈ W.erase e, (h k) ^ 2 := hb
                _ = (((1 / 8 : ℝ) ^ (W.erase e).card) * ∏ k ∈ W.erase e, (h k) ^ 2) *
                    (h e / 2) ^ q := by ring
            have hlim := rpow_limit (h e / 2)
              (((1 / 8 : ℝ) ^ (W.erase e).card) * ∏ k ∈ W.erase e, (h k) ^ 2)
              (|Fib W y|) (mu e) hx0 hx1 hC0 hepos hbound_q
            have hPeq : ∏ k ∈ W.erase e, (h k) ^ 2 = ∏ k ∈ W.erase e, (h k) ^ (mu k) := by
              apply Finset.prod_congr rfl
              intro k hk
              rw [he2 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)]
              exact (Real.rpow_natCast (h k) 2).symm
            have hA : (h e / 2) ^ (mu e) ≤ (h e) ^ (mu e) :=
              Real.rpow_le_rpow (le_of_lt hx0) (by linarith [hh_pos e]) (le_of_lt hepos)
            have hE1 : ((1 / 8 : ℝ) ^ (W.erase e).card) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hPnn : (0 : ℝ) ≤ ∏ k ∈ W.erase e, (h k) ^ (mu k) :=
              Finset.prod_nonneg (fun k hk => le_of_lt (Real.rpow_pos_of_pos (hh_pos k) _))
            have hxnn : (0 : ℝ) ≤ (h e / 2) ^ (mu e) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
            have hT : (1 : ℝ) ≤ 2 ^ W.card := one_le_pow₀ (by norm_num)
            have hmid : |Fib W y| ≤ ((1 : ℝ) * ∏ k ∈ W.erase e, (h k) ^ (mu k)) * (h e) ^ (mu e) := by
              refine hlim.trans ?_
              apply mul_le_mul
              · rw [hPeq]
                exact mul_le_mul_of_nonneg_right hE1 hPnn
              · exact hA
              · exact hxnn
              · exact mul_nonneg zero_le_one hPnn
            have hfin : |Fib W y| ≤ 2 ^ W.card * ∏ k ∈ W, (h k) ^ (mu k) := by
              rw [← Finset.mul_prod_erase W (fun k => (h k) ^ (mu k)) heW]
              refine hmid.trans ?_
              rw [one_mul, mul_comm (∏ k ∈ W.erase e, (h k) ^ (mu k)) ((h e) ^ (mu e))]
              simpa using mul_le_mul_of_nonneg_right hT
                (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hh_pos e) _)) hPnn)
            exact hfin
          · have hIgt : 1 < (W.filter (fun k => 0 < mu k ∧ mu k < 2)).card := not_le.mp hI
            obtain ⟨a, haJ, b, hbJ, hab⟩ := Finset.one_lt_card.mp hIgt
            have hpair : ∃ j ∈ W.filter (fun k => 0 < mu k ∧ mu k < 2),
                ∃ k ∈ W.filter (fun k => 0 < mu k ∧ mu k < 2), j ≠ k ∧ h j ≤ h k := by
              rcases le_total (h a) (h b) with hle | hle
              · exact ⟨a, haJ, b, hbJ, hab, hle⟩
              · exact ⟨b, hbJ, a, haJ, Ne.symm hab, hle⟩
            obtain ⟨j, hjJ, k, hkJ, hjk, hhjk⟩ := hpair
            have hjW : j ∈ W := (Finset.mem_filter.mp hjJ).1
            have hkW : k ∈ W := (Finset.mem_filter.mp hkJ).1
            have hjpos : 0 < mu j := (Finset.mem_filter.mp hjJ).2.1
            have hjlt : mu j < 2 := (Finset.mem_filter.mp hjJ).2.2
            have hkpos : 0 < mu k := (Finset.mem_filter.mp hkJ).2.1
            have hklt : mu k < 2 := (Finset.mem_filter.mp hkJ).2.2
            have hkj : k ≠ j := fun hh => hjk hh.symm
            have hkjW : k ∈ W.erase j := Finset.mem_erase.mpr ⟨hkj, hkW⟩
            let t : ℝ := min (2 - mu j) (mu k)
            have ht0 : 0 < t := lt_min (by linarith) hkpos
            have ht1 : t ≤ 2 - mu j := min_le_left _ _
            have ht2 : t ≤ mu k := min_le_right _ _
            let mu' : Fin d → ℝ := fun ℓ => if ℓ = j then mu j + t else if ℓ = k then mu k - t else mu ℓ
            have hmu'j : mu' j = mu j + t := by simp [mu']
            have hmu'k : mu' k = mu k - t := by simp [mu', hkj]
            have hmu'o : ∀ ℓ, ℓ ≠ j → ℓ ≠ k → mu' ℓ = mu ℓ := by
              intro ℓ h1 h3
              simp [mu', h1, h3]
            have h0' : ∀ ℓ ∈ W, 0 ≤ mu' ℓ := by
              intro ℓ hℓ
              by_cases hℓj : ℓ = j
              · rw [hℓj, hmu'j]; linarith
              · by_cases hℓk : ℓ = k
                · rw [hℓk, hmu'k]; linarith
                · rw [hmu'o ℓ hℓj hℓk]; exact h0 ℓ hℓ
            have h2' : ∀ ℓ ∈ W, mu' ℓ ≤ 2 := by
              intro ℓ hℓ
              by_cases hℓj : ℓ = j
              · rw [hℓj, hmu'j]; linarith
              · by_cases hℓk : ℓ = k
                · rw [hℓk, hmu'k]; linarith
                · rw [hmu'o ℓ hℓj hℓk]; exact h2 ℓ hℓ
            have hsum_eq : (∑ ℓ ∈ W, mu' ℓ) = ∑ ℓ ∈ W, mu ℓ := by
              have hsplitj : (∑ ℓ ∈ W, mu' ℓ) = mu' j + ∑ ℓ ∈ W.erase j, mu' ℓ := by
                conv_lhs => rw [← Finset.insert_erase hjW]
                rw [Finset.sum_insert (Finset.notMem_erase j W)]
              have hsplitk : (∑ ℓ ∈ W.erase j, mu' ℓ) = mu' k + ∑ ℓ ∈ (W.erase j).erase k, mu' ℓ := by
                conv_lhs => rw [← Finset.insert_erase hkjW]
                rw [Finset.sum_insert (Finset.notMem_erase k (W.erase j))]
              have hsplitj' : (∑ ℓ ∈ W, mu ℓ) = mu j + ∑ ℓ ∈ W.erase j, mu ℓ := by
                conv_lhs => rw [← Finset.insert_erase hjW]
                rw [Finset.sum_insert (Finset.notMem_erase j W)]
              have hsplitk' : (∑ ℓ ∈ W.erase j, mu ℓ) = mu k + ∑ ℓ ∈ (W.erase j).erase k, mu ℓ := by
                conv_lhs => rw [← Finset.insert_erase hkjW]
                rw [Finset.sum_insert (Finset.notMem_erase k (W.erase j))]
              have hPt : (∑ ℓ ∈ (W.erase j).erase k, mu' ℓ) = ∑ ℓ ∈ (W.erase j).erase k, mu ℓ := by
                refine Finset.sum_congr rfl ?_
                intro ℓ hℓ
                have h1 : ℓ ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ)
                have h3 : ℓ ≠ k := Finset.ne_of_mem_erase hℓ
                rw [hmu'o ℓ h1 h3]
              rw [hsplitj, hsplitk, hsplitj', hsplitk', hPt, hmu'j, hmu'k]
              ring
            have hsum' : (∑ ℓ ∈ W, mu' ℓ) < s := by
              rw [hsum_eq]
              exact hsum
            have hJlt : (W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)).card
                < (W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).card := by
              rcases le_total (2 - mu j) (mu k) with hcase | hcase
              · have ht : t = 2 - mu j := min_eq_left hcase
                have hsub : W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)
                    ⊆ (W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase j := by
                  intro ℓ hℓ
                  have hℓW : ℓ ∈ W := (Finset.mem_filter.mp hℓ).1
                  have hℓp : 0 < mu' ℓ := (Finset.mem_filter.mp hℓ).2.1
                  have hℓl : mu' ℓ < 2 := (Finset.mem_filter.mp hℓ).2.2
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hℓW, ?_, ?_⟩⟩
                  · intro hℓj
                    rw [hℓj, hmu'j, ht] at hℓl
                    linarith
                  · rcases eq_or_ne ℓ j with h1 | h1
                    · rw [h1]; exact hjpos
                    · rcases eq_or_ne ℓ k with h3 | h3
                      · rw [h3]; exact hkpos
                      · rw [← hmu'o ℓ h1 h3]; exact hℓp
                  · rcases eq_or_ne ℓ j with h1 | h1
                    · rw [h1]; exact hjlt
                    · rcases eq_or_ne ℓ k with h3 | h3
                      · rw [h3]; exact hklt
                      · rw [← hmu'o ℓ h1 h3]; exact hℓl
                have hcard : (W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)).card
                    ≤ ((W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase j).card :=
                  Finset.card_le_card hsub
                have herase : ((W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase j).card
                    = (W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).card - 1 :=
                  Finset.card_erase_of_mem hjJ
                omega
              · have ht : t = mu k := min_eq_right hcase
                have hsub : W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)
                    ⊆ (W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase k := by
                  intro ℓ hℓ
                  have hℓW : ℓ ∈ W := (Finset.mem_filter.mp hℓ).1
                  have hℓp : 0 < mu' ℓ := (Finset.mem_filter.mp hℓ).2.1
                  have hℓl : mu' ℓ < 2 := (Finset.mem_filter.mp hℓ).2.2
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hℓW, ?_, ?_⟩⟩
                  · intro hℓk
                    rw [hℓk, hmu'k, ht] at hℓp
                    simp at hℓp
                  · rcases eq_or_ne ℓ j with h1 | h1
                    · rw [h1]; exact hjpos
                    · rcases eq_or_ne ℓ k with h3 | h3
                      · rw [h3]; exact hkpos
                      · rw [← hmu'o ℓ h1 h3]; exact hℓp
                  · rcases eq_or_ne ℓ j with h1 | h1
                    · rw [h1]; exact hjlt
                    · rcases eq_or_ne ℓ k with h3 | h3
                      · rw [h3]; exact hklt
                      · rw [← hmu'o ℓ h1 h3]; exact hℓl
                have hcard : (W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)).card
                    ≤ ((W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase k).card :=
                  Finset.card_le_card hsub
                have herase : ((W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).erase k).card
                    = (W.filter (fun ℓ => 0 < mu ℓ ∧ mu ℓ < 2)).card - 1 :=
                  Finset.card_erase_of_mem hkJ
                omega
            have hmeas : (W.filter (fun ℓ => 0 < mu' ℓ ∧ mu' ℓ < 2)).card + (d + 1) * W.card < m := by
              rw [← hm]
              omega
            have hprod_le : ∏ ℓ ∈ W, (h ℓ) ^ (mu' ℓ) ≤ ∏ ℓ ∈ W, (h ℓ) ^ (mu ℓ) := by
              have hdec : ∀ (g : Fin d → ℝ), ∏ ℓ ∈ W, (h ℓ) ^ (g ℓ)
                  = (h j) ^ (g j) * ((h k) ^ (g k) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (g ℓ)) := by
                intro g
                rw [← Finset.mul_prod_erase W (fun ℓ => (h ℓ) ^ (g ℓ)) hjW]
                rw [← Finset.mul_prod_erase (W.erase j) (fun ℓ => (h ℓ) ^ (g ℓ)) hkjW]
              have hP : ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu' ℓ)
                  = ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ) := by
                refine Finset.prod_congr rfl ?_
                intro ℓ hℓ
                have h1 : ℓ ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ)
                have h3 : ℓ ≠ k := Finset.ne_of_mem_erase hℓ
                rw [hmu'o ℓ h1 h3]
              rw [hdec mu', hdec mu, hP, hmu'j, hmu'k]
              have hAj : (0 : ℝ) ≤ (h j) ^ (mu j) := le_of_lt (Real.rpow_pos_of_pos (hh_pos j) _)
              have hBk : (0 : ℝ) ≤ (h k) ^ (mu k - t) := le_of_lt (Real.rpow_pos_of_pos (hh_pos k) _)
              have hPnn : (0 : ℝ) ≤ ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ) :=
                Finset.prod_nonneg (fun ℓ _ => le_of_lt (Real.rpow_pos_of_pos (hh_pos ℓ) _))
              have hTjTk : (h j) ^ t ≤ (h k) ^ t :=
                Real.rpow_le_rpow (le_of_lt (hh_pos j)) hhjk (le_of_lt ht0)
              have hjadd : (h j) ^ (mu j + t) = (h j) ^ (mu j) * (h j) ^ t :=
                Real.rpow_add (hh_pos j) (mu j) t
              have hkadd : (h k) ^ (mu k) = (h k) ^ (mu k - t) * (h k) ^ t := by
                have h1 : (h k) ^ (mu k - t + t) = (h k) ^ (mu k - t) * (h k) ^ t :=
                  Real.rpow_add (hh_pos k) (mu k - t) t
                rwa [show mu k - t + t = mu k by ring] at h1
              rw [hjadd, hkadd]
              have hstep : (h j) ^ t * ((h k) ^ (mu k - t) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ))
                  ≤ (h k) ^ t * ((h k) ^ (mu k - t) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ)) :=
                mul_le_mul_of_nonneg_right hTjTk (mul_nonneg hBk hPnn)
              calc (h j) ^ (mu j) * (h j) ^ t * ((h k) ^ (mu k - t) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ))
                  = (h j) ^ (mu j) * ((h j) ^ t * ((h k) ^ (mu k - t) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ))) := by ring
                _ ≤ (h j) ^ (mu j) * ((h k) ^ t * ((h k) ^ (mu k - t) * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ))) :=
                    mul_le_mul_of_nonneg_left hstep hAj
                _ = (h j) ^ (mu j) * ((h k) ^ (mu k - t) * (h k) ^ t * ∏ ℓ ∈ (W.erase j).erase k, (h ℓ) ^ (mu ℓ)) := by ring
            have hIH := ih _ hmeas W mu' y rfl h0' h2' hsum' hy hadm
            exact hIH.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hfib : |Fib U z| ≤ (2 : ℝ) ^ U.card * ∏ k ∈ U, (h k) ^ (lam k) := by
    rcases lt_or_ge (∑ k ∈ U, lam k) s with hlt | hge
    · exact key _ U lam z rfl (fun k hk => le_of_lt (hlam k hk).1) (fun k hk => (hlam k hk).2)
        hlt hz hmarg
    · have heq : (∑ k ∈ U, lam k) = s := le_antisymm hsum hge
      have hx0 : 0 < ∏ k ∈ U, (h k) ^ (lam k) :=
        Finset.prod_pos (fun k hk => Real.rpow_pos_of_pos (hh_pos k) _)
      have hx1 : (∏ k ∈ U, (h k) ^ (lam k)) ≤ 1 :=
        Finset.prod_le_one (fun k hk => le_of_lt (Real.rpow_pos_of_pos (hh_pos k) _))
          (fun k hk => Real.rpow_le_one (le_of_lt (hh_pos k)) (hh_le_one k) (le_of_lt (hlam k hk).1))
      have hlim : |Fib U z| ≤ (2 : ℝ) ^ U.card * (∏ k ∈ U, (h k) ^ (lam k)) ^ (1 : ℝ) :=
        rpow_limit (∏ k ∈ U, (h k) ^ (lam k)) ((2 : ℝ) ^ U.card) (|Fib U z|) 1
          hx0 hx1 (by positivity) one_pos (by
            intro t ht0 ht1
            have hmass : (∑ k ∈ U, t * lam k) < s := by
              rw [← Finset.mul_sum]
              have hspos : 0 < ∑ k ∈ U, lam k := by rw [heq]; exact hs
              calc t * (∑ k ∈ U, lam k) < 1 * (∑ k ∈ U, lam k) :=
                  mul_lt_mul_of_pos_right ht1 hspos
                _ = s := by rw [heq, one_mul]
            have hkey := key _ U (fun k => t * lam k) z rfl
              (fun k hk => mul_nonneg (le_of_lt ht0) (le_of_lt (hlam k hk).1))
              (fun k hk => by nlinarith [le_of_lt ht0, ht1, (hlam k hk).1, (hlam k hk).2])
              hmass hz hmarg
            have hprod : ∏ k ∈ U, (h k) ^ (t * lam k) = (∏ k ∈ U, (h k) ^ (lam k)) ^ t := by
              rw [← Real.finset_prod_rpow U (fun k => (h k) ^ (lam k))
                (fun k hk => le_of_lt (Real.rpow_pos_of_pos (hh_pos k) _)) t]
              exact Finset.prod_congr rfl (fun k hk => by
                rw [mul_comm t (lam k), Real.rpow_mul (le_of_lt (hh_pos k))])
            rw [hprod] at hkey
            exact hkey)
      simpa using hlim
  simpa only [Fib, eps] using hfib
  /- @proof-region region.target-node.session.4136658320944ff0 end -/

end
end Statlib.Imported

