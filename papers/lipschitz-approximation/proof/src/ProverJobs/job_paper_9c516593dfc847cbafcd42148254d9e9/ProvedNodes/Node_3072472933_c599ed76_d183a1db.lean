import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_122440281_50420bf5_5089a6ea
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_1350523777_4d19f358_25b46032

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3072472933_c599ed76 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (R : Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin d))
    (hsmooth : ∀ (x : Fin d → ℝ), x ∈ R → ∀ τ : ↥S → ℝ,
      (∀ j : ↥S, |τ j| ≤ |h (j : Fin d)| / 2) →
      ContDiffAt ℝ ((((2 * S.card : ℕ) : ℕ∞)) : WithTop ℕ∞) G
        (x + ∑ j : ↥S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)))
    (hbound : ∀ (x : Fin d → ℝ), x ∈ R → ∀ τ : ↥S → ℝ,
      (∀ j : ↥S, |τ j| ≤ |h (j : Fin d)| / 2) →
      |mixedPartial G (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0)
        (x + ∑ j : ↥S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))| ≤ M),
    ∀ x ∈ R,
      |iterHolderDelta h S.toList G x| ≤ (∏ k ∈ S, ((h k) ^ 2 / 4)) * M := by
  /- @proof-region region.target-node.session.c392aab4489f8e60 begin -/
  intro d hd h R G M hM S hsmooth hbound x hx
  set Box : Set (Fin d → ℝ) :=
    {y | ∃ x0 ∈ R, ∃ τ : S → ℝ, (∀ k : S, |τ k| ≤ |h (k : Fin d)| / 2) ∧
      y = x0 + ∑ k : S, τ k • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ)} with hBox
  have hBoxR : ∀ x0 ∈ R, ∀ τ : S → ℝ, (∀ k : S, |τ k| ≤ |h (k : Fin d)| / 2) →
      x0 + ∑ k : S, τ k • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ) ∈ Box := by
    intro x0 hx0 τ hτ
    rw [hBox]
    exact ⟨x0, hx0, τ, hτ, rfl⟩
  have hbnd : ∀ y ∈ Box,
      |mixedPartial G (fun k : Fin d => if k ∈ S then 2 else 0) y| ≤ M := by
    intro y hy
    rw [hBox] at hy
    obtain ⟨x0, hx0, τ, hτ, rfl⟩ := hy
    exact hbound x0 hx0 τ hτ
  have hsmo : ∀ y ∈ Box, ContDiffAt ℝ (2 * S.card) G y := by
    intro y hy
    rw [hBox] at hy
    obtain ⟨x0, hx0, τ, hτ, rfl⟩ := hy
    exact hsmooth x0 hx0 τ hτ
  have hone : ∀ (φ φ' φ'' : ℝ → ℝ) (C s : ℝ), 0 ≤ C →
      (∀ t ∈ Set.Icc (-|s|) |s|, HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Set.Icc (-|s|) |s|, HasDerivAt φ' (φ'' t) t) →
      (∀ t ∈ Set.Icc (-|s|) |s|, |φ'' t| ≤ C) →
      |φ 0 - (1 / 2) * φ s - (1 / 2) * φ (-s)| ≤ s ^ 2 * C := by
    intro φ φ' φ'' C s hC hder hder2 hbd
    have hmem : ∀ t ∈ Set.Icc (-|s|) |s|, (-t) ∈ Set.Icc (-|s|) |s| := by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hneg : ∀ t ∈ Set.Icc (-|s|) |s|,
        HasDerivAt (fun σ : ℝ => φ (-σ)) (-(φ' (-t))) t := by
      intro t ht
      have hinner : HasDerivAt (fun σ : ℝ => -σ) (-1) t := by
        simpa using (hasDerivAt_id t).neg
      have hcomp := HasDerivAt.comp t (hder (-t) (hmem t ht)) hinner
      simpa using hcomp
    have hcomb : ∀ t ∈ Set.Icc (-|s|) |s|,
        HasDerivAt (fun σ : ℝ => φ σ + φ (-σ)) (φ' t - φ' (-t)) t := by
      intro t ht
      have hadd := (hder t ht).add (hneg t ht)
      simpa using hadd
    have hstep : ∀ t ∈ Set.Icc (-|s|) |s|, |φ' t - φ' (-t)| ≤ 2 * C * |s| := by
      intro t ht
      have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ') (f' := φ'') (s := Set.Icc (-|s|) |s|) (x := -t) (y := t) (C := C)
        (fun z hz => (hder2 z hz).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs]; exact hbd z hz)
        (convex_Icc (-|s|) |s|) (hmem t ht) ht
      rw [Real.norm_eq_abs] at hmain
      have htle : |t| ≤ |s| := abs_le.mpr ht
      have hdiff : t - (-t) = 2 * t := by ring
      have hn : ‖t - (-t)‖ = 2 * |t| := by
        rw [Real.norm_eq_abs, hdiff, abs_mul]
        norm_num
      rw [hn] at hmain
      calc |φ' t - φ' (-t)| ≤ C * (2 * |t|) := hmain
        _ = 2 * C * |t| := by ring
        _ ≤ 2 * C * |s| := by
            have h2C : 0 ≤ 2 * C := by linarith
            exact mul_le_mul_of_nonneg_left htle h2C
    have hout := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ : ℝ => φ σ + φ (-σ)) (f' := fun t => φ' t - φ' (-t))
      (s := Set.Icc (-|s|) |s|) (x := 0) (y := s) (C := 2 * C * |s|)
      (fun z hz => (hcomb z hz).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hstep z hz)
      (convex_Icc (-|s|) |s|)
      ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    rw [Real.norm_eq_abs] at hout
    have hkey : |(φ s + φ (-s)) - (φ 0 + φ 0)| ≤ (2 * C * |s|) * |s| := by
      simpa using hout
    have hsq : |s| * |s| = s ^ 2 := by
      rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_nonpos h]; ring
    have hform : φ 0 - (1 / 2) * φ s - (1 / 2) * φ (-s)
        = -((1 / 2) * ((φ s + φ (-s)) - (φ 0 + φ 0))) := by ring
    rw [hform, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc (1 / 2) * |(φ s + φ (-s)) - (φ 0 + φ 0)|
        ≤ (1 / 2) * ((2 * C * |s|) * |s|) :=
          mul_le_mul_of_nonneg_left hkey (by norm_num)
      _ = s ^ 2 * C := by
          have h : |s| * |s| = s ^ 2 := hsq
          calc (1 / 2 : ℝ) * ((2 * C * |s|) * |s|) = C * (|s| * |s|) := by ring
            _ = C * s ^ 2 := by rw [h]
            _ = s ^ 2 * C := by ring
  have hshift : ∀ (k : Fin d) (u : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (j : Fin d) (σ : ℝ),
      holderDelta h k u (b + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        = u (b + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ))
          - (1 / 2) * u ((b - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ))
          - (1 / 2) * u ((b + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
    intro k u b j σ
    have h1 : (b + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = (b - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      abel
    have h2 : (b + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = (b + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          + σ • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      abel
    simp only [holderDelta, h1, h2]
  have hsumDeriv : ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (u : ι → ℝ → ℝ) (u' : ι → ℝ)
      (σ : ℝ),
      (∀ i, HasDerivAt (u i) (u' i) σ) →
      HasDerivAt (fun t => ∑ i, u i t) (∑ i, u' i) σ := by
    intro ι i1 i2 u u' σ hu
    have key : ∀ s : Finset ι, (∀ i ∈ s, HasDerivAt (u i) (u' i) σ) →
        HasDerivAt (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, u' i) σ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simpa using (hasDerivAt_const σ (0 : ℝ))
      | insert a s ha ih =>
          intro hs
          have h1 : HasDerivAt (u a) (u' a) σ := hs a (Finset.mem_insert_self a s)
          have h2 : HasDerivAt (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, u' i) σ :=
            ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
          have h3 := h1.add h2
          simpa only [Finset.sum_insert ha] using h3
    exact key Finset.univ (fun i _ => hu i)
  have hsplice : ∀ (x0 : Fin d → ℝ) (τ v : S → ℝ),
      x0 + ((∑ k : S, τ k • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ))
        + (∑ k : S, v k • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ)))
        = x0 + ∑ k : S, (τ k + v k) • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ) := by
    intro x0 τ v
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => (add_smul (τ k) (v k) _).symm)
  have hshift1 : ∀ (x0 : Fin d → ℝ) (τ : S → ℝ) (k : S) (σ : ℝ),
      (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
        + σ • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ)
        = x0 + ∑ j : S, (τ j + (if j = k then σ else 0)) •
            (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
    intro x0 τ k σ
    have hsingle : σ • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ)
        = ∑ j : S, (if j = k then σ else 0) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [if_neg hb, zero_smul]
      · intro hc
        exact absurd (Finset.mem_univ k) hc
    rw [hsingle, ← hsplice x0 τ (fun j : S => if j = k then σ else 0), add_assoc]
  have hFzero : mixedPartial G (fun _ : Fin d => (0 : ℕ)) = G := by
    have hnil : ∀ l : List (Fin d), l.flatMap (fun k => List.replicate (0 : ℕ) k) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih => simp
    have hlist : List.flatMap (fun k => List.replicate (0 : ℕ) k) (List.finRange d) = [] :=
      hnil (List.finRange d)
    simp only [mixedPartial]
    rw [hlist]
    rfl
  have hcast : ∀ (p q : ℕ), p ≤ q → ((p : ℕ∞) : WithTop ℕ∞) ≤ ((q : ℕ∞) : WithTop ℕ∞) := by
    intro p q hpq
    exact_mod_cast hpq
  have hlin : ∀ (l : List (Fin d)) (m : Fin d → ℕ) (a : S) (τ : S → ℝ) (x0 : Fin d → ℝ),
      x0 ∈ R →
      (∀ k : S, |τ k| ≤ |h (k : Fin d)| / 2) →
      (∀ k : S, (k : Fin d) ∈ l.toFinset → τ k = 0) →
      τ a = 0 →
      (a : Fin d) ∉ l →
      l.Nodup → (∀ k ∈ l, k ∈ S) →
      (∑ i : Fin d, m i) + 1 ≤ 2 * S.card →
      ∀ (t : ℝ), |t| ≤ |h (a : Fin d)| / 2 →
      HasDerivAt (fun σ : ℝ => iterHolderDelta h l (mixedPartial G m)
          (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)
            + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
        (iterHolderDelta h l (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
          (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)
            + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) t := by
    intro l
    induction l with
    | nil =>
        intro m a τ x0 hx0 hb hz hza hnot hnod hsub hm t ht
        have hbnd2 : ∀ k : S, |τ k + (if k = a then t else 0)| ≤ |h (k : Fin d)| / 2 := by
          intro k
          by_cases hk : k = a
          · subst hk
            rw [if_pos rfl, hza, zero_add]
            exact ht
          · rw [if_neg hk, add_zero]
            exact hb k
        have hbox2 : (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
            + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ) ∈ Box := by
          rw [hshift1 x0 τ a t]
          exact hBoxR x0 hx0 _ hbnd2
        have hcd : ContDiffAt ℝ ((((∑ i : Fin d, m i) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) G
            ((x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
              + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)) :=
          ContDiffAt.of_le (hsmo _ hbox2) (hcast _ _ hm)
        exact (statopia_math_node_1350523777_4d19f358 d hd G m m a a 0 h).2.2.2.2.2.2.1 _ t hcd
    | cons k l' ih =>
        intro m a τ x0 hx0 hb hz hza hnot hnod hsub hm t ht
        have hkS : k ∈ S := hsub k List.mem_cons_self
        have hnd := List.nodup_cons.mp hnod
        have hknot : k ∉ l' := hnd.1
        have hnod' : l'.Nodup := hnd.2
        have hsub' : ∀ j ∈ l', j ∈ S := fun j hj => hsub j (List.mem_cons_of_mem k hj)
        have hnot' : (a : Fin d) ∉ l' := fun hh => hnot (List.mem_cons_of_mem k hh)
        have hane : (a : Fin d) ≠ k := by
          intro hh
          exact hnot (by rw [hh]; exact List.mem_cons_self)
        have hzk : τ ⟨k, hkS⟩ = 0 := by
          refine hz ⟨k, hkS⟩ ?_
          rw [List.mem_toFinset]
          exact List.mem_cons_self
        have hzak : a ≠ (⟨k, hkS⟩ : S) := by
          intro hh
          exact hane (by rw [hh])
        set τm : S → ℝ := fun j => τ j + (if j = (⟨k, hkS⟩ : S) then -(h k / 2) else 0) with hτm
        set τp : S → ℝ := fun j => τ j + (if j = (⟨k, hkS⟩ : S) then (h k / 2) else 0) with hτp
        have hbndm : ∀ j : S, |τm j| ≤ |h (j : Fin d)| / 2 := by
          intro j
          have hvv : τm j = τ j + (if j = (⟨k, hkS⟩ : S) then -(h k / 2) else 0) := rfl
          rw [hvv]
          by_cases hj : j = (⟨k, hkS⟩ : S)
          · subst hj
            rw [if_pos rfl, hzk, zero_add, abs_neg, abs_div]
            norm_num
          · rw [if_neg hj, add_zero]
            exact hb j
        have hbndp : ∀ j : S, |τp j| ≤ |h (j : Fin d)| / 2 := by
          intro j
          have hvv : τp j = τ j + (if j = (⟨k, hkS⟩ : S) then (h k / 2) else 0) := rfl
          rw [hvv]
          by_cases hj : j = (⟨k, hkS⟩ : S)
          · subst hj
            rw [if_pos rfl, hzk, zero_add, abs_div]
            norm_num
          · rw [if_neg hj, add_zero]
            exact hb j
        have hzme : ∀ j : S, (j : Fin d) ∈ l'.toFinset →
            τ j + (if j = (⟨k, hkS⟩ : S) then -(h k / 2) else 0) = 0 := by
          intro j hj
          have hjl : (j : Fin d) ∈ l' := by simpa using hj
          have hne : j ≠ (⟨k, hkS⟩ : S) := by
            intro hh
            have hval : (j : Fin d) = k := by rw [hh]
            exact hknot (hval ▸ hjl)
          rw [if_neg hne, add_zero]
          exact hz j (by rw [List.mem_toFinset]; exact List.mem_cons_of_mem k hjl)
        have hzm : ∀ j : S, (j : Fin d) ∈ l'.toFinset → τm j = 0 := by
          intro j hj
          exact hzme j hj
        have hzpe : ∀ j : S, (j : Fin d) ∈ l'.toFinset →
            τ j + (if j = (⟨k, hkS⟩ : S) then (h k / 2) else 0) = 0 := by
          intro j hj
          have hjl : (j : Fin d) ∈ l' := by simpa using hj
          have hne : j ≠ (⟨k, hkS⟩ : S) := by
            intro hh
            have hval : (j : Fin d) = k := by rw [hh]
            exact hknot (hval ▸ hjl)
          rw [if_neg hne, add_zero]
          exact hz j (by rw [List.mem_toFinset]; exact List.mem_cons_of_mem k hjl)
        have hzp : ∀ j : S, (j : Fin d) ∈ l'.toFinset → τp j = 0 := by
          intro j hj
          exact hzpe j hj
        have hzam : τm a = 0 := by
          have hvv : τm a = τ a + (if a = (⟨k, hkS⟩ : S) then -(h k / 2) else 0) := rfl
          rw [hvv, if_neg hzak, add_zero, hza]
        have hzap : τp a = 0 := by
          have hvv : τp a = τ a + (if a = (⟨k, hkS⟩ : S) then (h k / 2) else 0) := rfl
          rw [hvv, if_neg hzak, add_zero, hza]
        have hBm : (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
            - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
            = x0 + ∑ j : S, τm j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact hshift1 x0 τ ⟨k, hkS⟩ (-(h k / 2))
        have hBp : (x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
            + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
            = x0 + ∑ j : S, τp j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) :=
          hshift1 x0 τ ⟨k, hkS⟩ (h k / 2)
        set P : Fin d → ℝ := x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) with hP
        have hBmP : P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
            = x0 + ∑ j : S, τm j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
          rw [hP, sub_eq_add_neg, ← neg_smul]
          exact hshift1 x0 τ ⟨k, hkS⟩ (-(h k / 2))
        have hBpP : P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
            = x0 + ∑ j : S, τp j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
          rw [hP]
          exact hshift1 x0 τ ⟨k, hkS⟩ (h k / 2)
        have hz' : ∀ j : S, (j : Fin d) ∈ l'.toFinset → τ j = 0 := by
          intro j hj
          exact hz j (by rw [List.mem_toFinset]; exact List.mem_cons_of_mem k (by simpa using hj))
        have hder0 : HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              (P + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
            (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              (P + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) t :=
          ih m a τ x0 hx0 hb hz' hza hnot' hnod' hsub' hm t ht
        have hderm0 : HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
            (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) t := by
          have hih := ih m a τm x0 hx0 hbndm hzm hzam hnot' hnod' hsub' hm t ht
          have hf : (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((x0 + ∑ j : S, τm j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
              = (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) := by
            funext σ
            rw [← hBmP]
          have hv : iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((x0 + ∑ j : S, τm j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              = iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)) := by
            rw [← hBmP]
          rw [hf, hv] at hih
          exact hih
        have hderp0 : HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
            (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) t := by
          have hih := ih m a τp x0 hx0 hbndp hzp hzap hnot' hnod' hsub' hm t ht
          have hf : (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((x0 + ∑ j : S, τp j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
              = (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
              ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) := by
            funext σ
            rw [← hBpP]
          have hv : iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((x0 + ∑ j : S, τp j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              = iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)) := by
            rw [← hBpP]
          rw [hf, hv] at hih
          exact hih
        have hcomb : HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
                (P + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                  ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                  ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
            (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                (P + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                  ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                  ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) t :=
          (hder0.sub (hderm0.const_mul (1 / 2))).sub (hderp0.const_mul (1 / 2))
        have hfun : (fun σ : ℝ => iterHolderDelta h (k :: l') (mixedPartial G m)
            (P + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)))
            = (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m)
                (P + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                  ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                  ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + σ • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))) := by
          funext σ
          rw [show iterHolderDelta h (k :: l') (mixedPartial G m)
              = holderDelta h k (iterHolderDelta h l' (mixedPartial G m)) from rfl]
          exact hshift k (iterHolderDelta h l' (mixedPartial G m)) P (a : Fin d) σ
        have hval : iterHolderDelta h (k :: l') (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
            (P + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
            = iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                (P + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                  ((P - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
                  ((P + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
                    + t • (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ)) := by
          rw [show iterHolderDelta h (k :: l') (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))
              = holderDelta h k
                  (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ)))) from rfl]
          exact hshift k (iterHolderDelta h l' (mixedPartial G (m + Pi.single (a : Fin d) (1 : ℕ))))
            P (a : Fin d) t
        rw [hfun, hval]
        exact hcomb
  have main : ∀ (l : List (Fin d)), l.Nodup → (∀ k ∈ l, k ∈ S) →
      ∀ (x0 : Fin d → ℝ), x0 ∈ R → ∀ (τ : S → ℝ),
        (∀ k : S, (k : Fin d) ∈ l.toFinset → τ k = 0) →
        (∀ k : S, |τ k| ≤ |h (k : Fin d)| / 2) →
        |iterHolderDelta h l
            (mixedPartial G (fun k : Fin d => if k ∈ S \ l.toFinset then 2 else 0))
            (x0 + ∑ k : S, τ k • (Pi.single (k : Fin d) (1 : ℝ) : Fin d → ℝ))|
          ≤ (∏ k ∈ l.toFinset, (h (k : Fin d)) ^ 2 / 4) * M := by
    intro l
    induction l with
    | nil =>
        intro _ _ x0 hx0 τ _ hb
        have hfun : (fun k : Fin d => if k ∈ S \ ([] : List (Fin d)).toFinset then 2 else 0)
            = (fun k : Fin d => if k ∈ S then 2 else 0) := by
          funext k
          simp
        have hprod : (∏ k ∈ ([] : List (Fin d)).toFinset, (h (k : Fin d)) ^ 2 / 4) = 1 := by
          simp
        rw [hfun, hprod, one_mul]
        exact hbound x0 hx0 τ hb
    | cons a l' ih =>
        intro hnod hsub x0 hx0 τ hzero hb
        have haS : a ∈ S := hsub a List.mem_cons_self
        have hnd := List.nodup_cons.mp hnod
        have hanot : a ∉ l' := hnd.1
        have hnod' : l'.Nodup := hnd.2
        have hsub' : ∀ k ∈ l', k ∈ S := fun k hk => hsub k (List.mem_cons_of_mem a hk)
        have haF : a ∉ l'.toFinset := by simpa using hanot
        have hza : τ ⟨a, haS⟩ = 0 := by
          refine hzero ⟨a, haS⟩ ?_
          rw [List.mem_toFinset]
          exact List.mem_cons_self
        set m : Fin d → ℕ := fun k => if k ∈ S \ (a :: l').toFinset then 2 else 0 with hm
        have hsingle : ∀ i : Fin d,
            (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ) i = if i = a then 1 else 0 := by
          intro i
          by_cases hi : i = a
          · subst hi
            simp
          · simp [hi]
        have hsingle_sum : ∑ i : Fin d, (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ) i = 1 := by
          rw [Finset.sum_eq_single a]
          · rw [hsingle a, if_pos rfl]
          · intro b _ hb'
            rw [hsingle b, if_neg hb']
          · intro hc
            exact absurd (Finset.mem_univ a) hc
        have hmle : ∀ i : Fin d, m i ≤ 2 := by
          intro i
          simp only [hm]
          by_cases hi : i ∈ S \ (a :: l').toFinset
          · rw [if_pos hi]
          · rw [if_neg hi]
            norm_num
        have hsupp : (∑ i : Fin d, m i) = ∑ i ∈ S.erase a, m i := by
          rw [eq_comm]
          refine Finset.sum_subset (Finset.subset_univ (S.erase a)) ?_
          intro i _ hi
          simp only [hm]
          by_cases hic : i ∈ S \ (a :: l').toFinset
          · rw [if_pos hic]
            exfalso
            apply hi
            obtain ⟨hS, hni⟩ := Finset.mem_sdiff.mp hic
            have hia : i ≠ a := by
              intro he
              subst he
              exact hni (List.mem_toFinset.mpr List.mem_cons_self)
            exact Finset.mem_erase.mpr ⟨hia, hS⟩
          · rw [if_neg hic]
        have hsum_le : (∑ i : Fin d, m i) ≤ (S.card - 1) * 2 := by
          rw [hsupp]
          calc ∑ i ∈ S.erase a, m i ≤ ∑ _i ∈ S.erase a, (2 : ℕ) :=
                Finset.sum_le_sum (fun i _ => hmle i)
            _ = (S.erase a).card * 2 := by simp
            _ = (S.card - 1) * 2 := by rw [Finset.card_erase_of_mem haS]
        have hcard : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
        have hbudget1 : (∑ i : Fin d, m i) + 1 ≤ 2 * S.card := by omega
        have hsgain : (∑ i : Fin d, ((m + Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ)) i)
            = (∑ i : Fin d, m i) + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hsingle_sum]
        have hbudget2 : (∑ i : Fin d, ((m + Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ)) i) + 1
            ≤ 2 * S.card := by
          rw [hsgain]
          omega
        have hzero' : ∀ k : S, (k : Fin d) ∈ l'.toFinset → τ k = 0 := by
          intro k hk
          have hkl : (k : Fin d) ∈ l' := by simpa using hk
          exact hzero k (by rw [List.mem_toFinset]; exact List.mem_cons_of_mem a hkl)
        have hpt : ∀ k : Fin d,
            (((m + (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ))
              + (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ))) k
              = (if k ∈ S \ l'.toFinset then 2 else 0) := by
          intro k
          rw [Pi.add_apply, Pi.add_apply, hsingle k]
          by_cases hk : k = a
          · have hne : ¬ (a ∈ S \ (a :: l').toFinset) := by
              rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
              rintro ⟨-, h2⟩
              exact h2 (Or.inl rfl)
            have hmem : a ∈ S \ l'.toFinset := by
              rw [Finset.mem_sdiff, List.mem_toFinset]
              exact ⟨haS, hanot⟩
            rw [hk, if_pos rfl, if_pos hmem]
            simp only [hm]
            rw [if_neg hne]
          · have hiff : k ∈ S \ (a :: l').toFinset ↔ k ∈ S \ l'.toFinset := by
              rw [Finset.mem_sdiff, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset,
                List.mem_cons]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨h1, fun hh => h2 (Or.inr hh)⟩
              · rintro ⟨h1, h2⟩
                exact ⟨h1, fun hh => hh.elim (fun he => absurd he hk) h2⟩
            rw [if_neg hk]
            by_cases h3 : k ∈ S \ l'.toFinset
            · rw [if_pos h3]
              simp only [hm]
              rw [if_pos (hiff.mpr h3)]
            · rw [if_neg h3]
              simp only [hm]
              rw [if_neg (fun hh => h3 (hiff.mp hh))]
        have hidx : (m + Pi.single (a : Fin d) (1 : ℕ)) + Pi.single (a : Fin d) (1 : ℕ)
            = fun k : Fin d => if k ∈ S \ l'.toFinset then 2 else 0 :=
          funext hpt
        set B : Fin d → ℝ := x0 + ∑ j : S, τ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) with hB
        set e : Fin d → ℝ := (Pi.single (a : Fin d) (1 : ℝ) : Fin d → ℝ) with he
        set m1 : Fin d → ℕ := m + (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ) with hm1
        set m2 : Fin d → ℕ := m1 + (Pi.single (a : Fin d) (1 : ℕ) : Fin d → ℕ) with hm2
        have hidx' : m2 = fun k : Fin d => if k ∈ S \ l'.toFinset then 2 else 0 := by
          rw [hm2, hm1]
          exact hidx
        have hder1 : ∀ t : ℝ, |t| ≤ |h (a : Fin d)| / 2 → HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m) (B + σ • e))
            (iterHolderDelta h l' (mixedPartial G m1) (B + t • e)) t :=
          hlin l' m ⟨a, haS⟩ τ x0 hx0 hb hzero' hza hanot hnod' hsub' hbudget1
        have hder2 : ∀ t : ℝ, |t| ≤ |h (a : Fin d)| / 2 → HasDerivAt
            (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m1) (B + σ • e))
            (iterHolderDelta h l' (mixedPartial G m2) (B + t • e)) t :=
          hlin l' m1 ⟨a, haS⟩ τ x0 hx0 hb hzero' hza hanot hnod' hsub' hbudget2
        set C : ℝ := (∏ k ∈ l'.toFinset, (h (k : Fin d)) ^ 2 / 4) * M with hCdef
        have hC : 0 ≤ C := by
          rw [hCdef]
          positivity
        have htabs : ∀ t : ℝ, t ∈ Set.Icc (-|h (a : Fin d) / 2|) |h (a : Fin d) / 2| →
            |t| ≤ |h (a : Fin d)| / 2 := by
          intro t ht
          have h2 : |h (a : Fin d) / 2| = |h (a : Fin d)| / 2 := by
            rw [abs_div]
            norm_num
          rw [h2] at ht
          exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hder1I : ∀ t ∈ Set.Icc (-|h (a : Fin d) / 2|) |h (a : Fin d) / 2|,
            HasDerivAt (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m) (B + σ • e))
              (iterHolderDelta h l' (mixedPartial G m1) (B + t • e)) t :=
          fun t ht => hder1 t (htabs t ht)
        have hder2I : ∀ t ∈ Set.Icc (-|h (a : Fin d) / 2|) |h (a : Fin d) / 2|,
            HasDerivAt (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m1) (B + σ • e))
              (iterHolderDelta h l' (mixedPartial G m2) (B + t • e)) t :=
          fun t ht => hder2 t (htabs t ht)
        have hbd : ∀ t ∈ Set.Icc (-|h (a : Fin d) / 2|) |h (a : Fin d) / 2|,
            |iterHolderDelta h l' (mixedPartial G m2) (B + t • e)| ≤ C := by
          intro t ht
          have hBt : B + t • e
              = x0 + ∑ j : S, (τ j + (if j = (⟨a, haS⟩ : S) then t else 0)) •
                  (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by
            rw [hB, he]
            exact hshift1 x0 τ ⟨a, haS⟩ t
          rw [hidx', hBt, hCdef]
          refine ih hnod' hsub' x0 hx0
            (fun j : S => τ j + (if j = (⟨a, haS⟩ : S) then t else 0)) ?_ ?_
          · intro k hk
            change τ k + (if k = (⟨a, haS⟩ : S) then t else 0) = 0
            by_cases hka : k = (⟨a, haS⟩ : S)
            · have hka' : (k : Fin d) = a := by rw [hka]
              exact absurd (hka' ▸ hk) haF
            · rw [if_neg hka, add_zero]
              exact hzero' k hk
          · intro k
            change |τ k + (if k = (⟨a, haS⟩ : S) then t else 0)| ≤ |h (k : Fin d)| / 2
            by_cases hka : k = (⟨a, haS⟩ : S)
            · rw [if_pos hka]
              have hv : τ k = 0 := by rw [hka]; exact hza
              rw [hv, zero_add]
              have hle : |t| ≤ |h (k : Fin d)| / 2 := by rw [hka]; exact htabs t ht
              exact hle
            · rw [if_neg hka, add_zero]
              exact hb k
        have hkey := hone (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m) (B + σ • e))
          (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m1) (B + σ • e))
          (fun σ : ℝ => iterHolderDelta h l' (mixedPartial G m2) (B + σ • e))
          C (h (a : Fin d) / 2) hC hder1I hder2I hbd
        have hkey' : |iterHolderDelta h l' (mixedPartial G m) (B + (0 : ℝ) • e)
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m) (B + (h (a : Fin d) / 2) • e)
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                  (B + (-(h (a : Fin d) / 2)) • e)| ≤ (h (a : Fin d) / 2) ^ 2 * C := hkey
        have hU : iterHolderDelta h (a :: l') (mixedPartial G m) B
            = (iterHolderDelta h l' (mixedPartial G m) B
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m) (B - (h (a : Fin d) / 2) • e)
              - (1 / 2) * iterHolderDelta h l' (mixedPartial G m) (B + (h (a : Fin d) / 2) • e)) :=
          rfl
        rw [hU]
        have h0w : iterHolderDelta h l' (mixedPartial G m) B
            = iterHolderDelta h l' (mixedPartial G m) (B + (0 : ℝ) • e) := by
          rw [zero_smul, add_zero]
        have hmw : iterHolderDelta h l' (mixedPartial G m) (B - (h (a : Fin d) / 2) • e)
            = iterHolderDelta h l' (mixedPartial G m) (B + (-(h (a : Fin d) / 2)) • e) := by
          rw [neg_smul, sub_eq_add_neg]
        rw [h0w, hmw]
        have hswap :
            (iterHolderDelta h l' (mixedPartial G m) (B + (0 : ℝ) • e)
                - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                    (B + (-(h (a : Fin d) / 2)) • e)
                - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                    (B + (h (a : Fin d) / 2) • e))
              = (iterHolderDelta h l' (mixedPartial G m) (B + (0 : ℝ) • e)
                - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                    (B + (h (a : Fin d) / 2) • e)
                - (1 / 2) * iterHolderDelta h l' (mixedPartial G m)
                    (B + (-(h (a : Fin d) / 2)) • e)) := by
          ring
        rw [hswap]
        have hprod : (∏ k ∈ (a :: l').toFinset, (h (k : Fin d)) ^ 2 / 4)
            = ((h (a : Fin d)) ^ 2 / 4) * (∏ k ∈ l'.toFinset, (h (k : Fin d)) ^ 2 / 4) := by
          rw [List.toFinset_cons, Finset.prod_insert haF]
        refine le_trans hkey' ?_
        rw [hprod, hCdef]
        apply le_of_eq
        ring
  have hmain := main S.toList (Finset.nodup_toList S)
    (fun k hk => by simpa using hk) x hx (fun _ => 0) (fun k _ => rfl)
    (fun k => by simp only [Pi.zero_apply, abs_zero]; positivity)
  rw [Finset.toList_toFinset] at hmain
  have hidx0 : (fun k : Fin d => if k ∈ S \ S then 2 else 0) = (fun _ : Fin d => (0 : ℕ)) := by
    funext k
    simp
  rw [hidx0, hFzero] at hmain
  simpa using hmain
  /- @proof-region region.target-node.session.c392aab4489f8e60 end -/

end Statlib.Imported

