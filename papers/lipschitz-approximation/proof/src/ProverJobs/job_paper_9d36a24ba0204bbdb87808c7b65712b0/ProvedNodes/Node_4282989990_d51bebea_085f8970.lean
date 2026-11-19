import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2520867973_7d7a88b7_639faa6e
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_618370061_cf236fa8_0a3a2c44

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_4282989990_d51bebea : ∀ (k B P D : ℕ) (hB : 1 ≤ B) (G : Net 2 B) (hGw : G.width ≤ 20) (hGr : G.rho ≤ 3)
    (rest : Net k D),
    ∃ N : Net k (D + B + 1), ∃ I1 : Finset (Finset (Fin k)),
      (∀ x : Fin k → ℝ,
        N.eval x = rest.eval (fun q : Fin k =>
          if (q : ℕ) < P then
            max (G.eval (fun r : Fin 2 =>
              if h : 2 * (q : ℕ) + (r : ℕ) < k then
                x ⟨2 * (q : ℕ) + (r : ℕ), h⟩
              else 1)) 0
          else 1)) ∧
      N.width ≤ max k (max rest.width (P * 20)) ∧
      (∀ I0 : Finset (Finset (Fin k)), N.rhoAux I0 ≤ 3 * rest.rhoAux I1) := by
  /- @proof-region region.target-node.session.948597584413d4f6 begin -/
  intro k B P D hB G hGwidth hrho rest
  classical
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have sSup_empty_set : sSup (∅ : Set ℝ) = 0 := by
      rw [Real.sSup_def]
      split_ifs with h
      · obtain ⟨z, hz⟩ := h.1
        simp at hz
      · rfl
    have key : ∀ {s : Set ℝ}, (∀ c ∈ s, c = 0) → sSup s = 0 := by
      intro s hs
      rcases Set.eq_empty_or_nonempty s with h | hne
      · rw [h]
        exact sSup_empty_set
      · refine le_antisymm ?_ ?_
        · exact Real.sSup_le (fun y hy => by simp [hs y hy]) le_rfl
        · obtain ⟨z, hz⟩ := hne
          exact Real.sSup_nonneg' ⟨z, hz, by simp [hs z hz]⟩
    have opNorm_zero : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
        (∀ i j, A i j = 0) → opNormSpectral A = 0 := by
      intro ι κ _ _ A hA
      unfold opNormSpectral
      apply key
      rintro c ⟨x, hx, hc⟩
      rw [hc]
      simp [hA]
    have ssnp_empty : ∀ {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ)
        (Irows : Finset (Finset (Fin a))) (Jcols : Finset (Finset (Fin b))),
        Jcols = ∅ → ssnpNorm Irows Jcols W = 0 := by
      intro a b W Irows Jcols hJeq
      unfold ssnpNorm
      apply key
      rintro c ⟨I, hI, J, hJ, hc⟩
      rw [hJeq] at hJ
      simp at hJ
    have ssnp_zero : ∀ {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ), (∀ i j, W i j = 0) →
        ∀ (Irows : Finset (Finset (Fin a))) (Jcols : Finset (Finset (Fin b))),
        ssnpNorm Irows Jcols W = 0 := by
      intro a b W hw Irows Jcols
      unfold ssnpNorm
      apply key
      rintro c ⟨I, hI, J, hJ, hc⟩
      rw [hc]
      exact opNorm_zero _ (fun i j => by simp [hw])
    have eval_step0 : ∀ (D' : ℕ) (N' : Net 0 D') (x : Fin 0 → ℝ),
        (Net.step (d := 0) (D := D') 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)
          N').eval x = N'.eval x := by
      intro D' N' x
      simp only [Net.eval]
      exact congrArg N'.eval (funext fun q => q.elim0)
    have hrest0 : rest.rhoAux (∅ : Finset (Finset (Fin 0))) = 0 := by
      cases rest with
      | base d W b => exact ssnp_empty W {Finset.univ} ∅ rfl
      | step m W b rest' =>
          have hz : ssnpNorm (admissibleIdx W b) (∅ : Finset (Finset (Fin 0))) W = 0 :=
            ssnp_empty W (admissibleIdx W b) ∅ rfl
          simp only [Net.rhoAux, hz, zero_mul]
    have width_step0 : ∀ (D' : ℕ) (N' : Net 0 D'),
        N'.width ≤ max 0 (max rest.width (P * 20)) →
        (Net.step (d := 0) (D := D') 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)
          N').width ≤ max 0 (max rest.width (P * 20)) := by
      intro D' N' hN
      have hw : (Net.step (d := 0) (D := D') 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)
          (0 : Fin 0 → ℝ) N').width = max 0 N'.width := by
        simp only [Net.width]
      rw [hw]
      exact max_le (Nat.zero_le _) hN
    have rho_step0 : ∀ (D' : ℕ) (N' : Net 0 D') (I0 : Finset (Finset (Fin 0))),
        (Net.step (d := 0) (D := D') 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)
          N').rhoAux I0 ≤ 3 * rest.rhoAux (∅ : Finset (Finset (Fin 0))) := by
      intro D' N' I0
      have hz : ssnpNorm (admissibleIdx (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)) I0
          (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 :=
        ssnp_zero (0 : Matrix (Fin 0) (Fin 0) ℝ) (fun i j => by simp)
          (admissibleIdx (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)) I0
      simp only [Net.rhoAux, hz, zero_mul]
      rw [hrest0]
      simp
    have main : ∀ n : ℕ, ∃ N : Net 0 (D + (n + 1)),
        (∀ x : Fin 0 → ℝ, N.eval x = rest.eval (fun _ : Fin 0 => 0)) ∧
        (N.width ≤ max 0 (max rest.width (P * 20))) ∧
        (∀ I0 : Finset (Finset (Fin 0)),
          N.rhoAux I0 ≤ 3 * rest.rhoAux (∅ : Finset (Finset (Fin 0)))) := by
      intro n
      induction n with
      | zero =>
          have hcast : D + 1 = D + (0 + 1) := by simp
          refine hcast ▸ ⟨Net.step (d := 0) (D := D) 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)
            (0 : Fin 0 → ℝ) rest, ?_, ?_, ?_⟩
          · intro x
            exact (eval_step0 D rest x).trans (congrArg rest.eval (funext fun q => q.elim0))
          · exact width_step0 D rest (le_trans (le_max_left rest.width (P * 20))
              (le_max_right 0 (max rest.width (P * 20))))
          · exact rho_step0 D rest
      | succ n ih =>
          obtain ⟨N', ha, hb, hc⟩ := ih
          have hcast : D + (n + 1) + 1 = D + ((n + 1) + 1) := by omega
          refine hcast ▸ ⟨Net.step (d := 0) (D := D + (n + 1)) 0
            (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ) N', ?_, ?_, ?_⟩
          · intro x
            exact (eval_step0 (D + (n + 1)) N' x).trans (ha x)
          · exact width_step0 (D + (n + 1)) N' hb
          · exact rho_step0 (D + (n + 1)) N'
    have hcast : D + ((B' + 1) + 1) = (D + (B' + 1)) + 1 := by omega
    obtain ⟨N, ha, hb, hc⟩ := hcast ▸ (main (B' + 1))
    refine ⟨N, ∅, ?_, hb, hc⟩
    intro x
    exact (ha x).trans (congrArg rest.eval (funext fun q => q.elim0))
  · obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    cases G with
    | step m W b G' =>
      have natrec_eq : ∀ (Dt r : ℕ), Nat.rec Dt (fun _ ih => ih + 1) r = Dt + r := by
        intro Dt r
        induction r with
        | zero =>
          show Dt = Dt + 0
          omega
        | succ r ih =>
          have h1 : Nat.rec Dt (fun _ ih => ih + 1) (r + 1)
              = Nat.rec Dt (fun _ ih => ih + 1) r + 1 := rfl
          rw [h1, ih]
          omega
      have sum_split : ∀ (nn : ℕ) (F : Fin P × Fin nn → ℝ),
          (∑ j : Fin (P * nn), F (finProdFinEquiv.symm j)) = ∑ p : Fin P, ∑ r : Fin nn, F (p, r) := by
        intro nn F
        rw [Fintype.sum_equiv finProdFinEquiv.symm
          (fun j : Fin (P * nn) => F (finProdFinEquiv.symm j)) F (fun j => rfl)]
        exact Fintype.sum_prod_type F
      have midSum : ∀ (a c : ℕ) (W' : Matrix (Fin a) (Fin c) ℝ) (v : Fin (P * c) → ℝ)
          (p : Fin P) (i : Fin a),
          (∑ j : Fin (P * c),
            (if p = (finProdFinEquiv.symm j).1 then W' i (finProdFinEquiv.symm j).2 else 0) * v j)
            = ∑ r : Fin c, W' i r * v (finProdFinEquiv (p, r)) := by
        intro a c W' v p i
        have hv : (∑ j : Fin (P * c),
            (if p = (finProdFinEquiv.symm j).1 then W' i (finProdFinEquiv.symm j).2 else 0) * v j)
            = ∑ j : Fin (P * c),
            (if p = (finProdFinEquiv.symm j).1 then W' i (finProdFinEquiv.symm j).2 else 0)
              * v (finProdFinEquiv (finProdFinEquiv.symm j)) :=
          Finset.sum_congr rfl (fun j _ => by rw [Equiv.apply_symm_apply])
        rw [hv, sum_split c
          (fun w : Fin P × Fin c => (if p = w.1 then W' i w.2 else 0) * v (finProdFinEquiv w))]
        rw [Finset.sum_eq_single p]
        · simp
        · intro b _ hb
          simp [show ¬ (p = b) from fun h => hb h.symm]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      have lastSum : ∀ (c : ℕ) (w0 : Fin c → ℝ) (v : Fin (P * c) → ℝ) (q : Fin k)
          (hn : (q : ℕ) < P),
          (∑ u : Fin (P * c),
            (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then w0 (finProdFinEquiv.symm u).2 else 0)
              * v u)
            = ∑ r : Fin c, w0 r * v (finProdFinEquiv (⟨(q : ℕ), hn⟩, r)) := by
        intro c w0 v q hn
        have hv : (∑ u : Fin (P * c),
            (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then w0 (finProdFinEquiv.symm u).2 else 0)
              * v u)
            = ∑ u : Fin (P * c),
            (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then w0 (finProdFinEquiv.symm u).2 else 0)
              * v (finProdFinEquiv (finProdFinEquiv.symm u)) :=
          Finset.sum_congr rfl (fun u _ => by rw [Equiv.apply_symm_apply])
        rw [hv, sum_split c
          (fun w : Fin P × Fin c => (if (w.1 : ℕ) = (q : ℕ) then w0 w.2 else 0) * v (finProdFinEquiv w))]
        rw [Finset.sum_eq_single (⟨(q : ℕ), hn⟩ : Fin P)]
        · simp
        · intro b _ hb
          have hnb : ¬ ((b : ℕ) = (q : ℕ)) := by
            intro h
            exact hb (Fin.ext (by rw [h]))
          simp [hnb]
        · intro hp
          exact absurd (Finset.mem_univ _) hp
      have stepEval : ∀ {dd DDc mm : ℕ} (Wm : Matrix (Fin mm) (Fin dd) ℝ) (bm : Fin mm → ℝ)
          (R' : Net mm DDc) (v : Fin dd → ℝ),
          (Net.step mm Wm bm R').eval v
            = R'.eval (fun u : Fin mm => max ((∑ j : Fin dd, Wm u j * v j) + bm u) 0) := by
        intro dd DDc mm Wm bm R' v
        rfl
      have stepWidth : ∀ {dd DDc mm : ℕ} (Wm : Matrix (Fin mm) (Fin dd) ℝ) (bm : Fin mm → ℝ)
          (R' : Net mm DDc), (Net.step mm Wm bm R').width = max dd R'.width := by
        intro dd DDc mm Wm bm R'
        rfl
      have midEval : ∀ (a c : ℕ) (W' : Matrix (Fin a) (Fin c) ℝ) (b' : Fin a → ℝ)
          (v : Fin (P * c) → ℝ) (p : Fin P) (i : Fin a),
          max ((∑ j : Fin (P * c),
              (if (finProdFinEquiv.symm (finProdFinEquiv (p, i))).1 = (finProdFinEquiv.symm j).1 then
                W' (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2 (finProdFinEquiv.symm j).2 else 0) * v j)
              + b' (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2) 0
            = max ((∑ r : Fin c, W' i r * v (finProdFinEquiv (p, r))) + b' i) 0 := by
        intro a c W' b' v p i
        have hsum : (∑ j : Fin (P * c),
            (if (finProdFinEquiv.symm (finProdFinEquiv (p, i))).1 = (finProdFinEquiv.symm j).1 then
              W' (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2 (finProdFinEquiv.symm j).2 else 0) * v j)
            = ∑ r : Fin c, W' i r * v (finProdFinEquiv (p, r)) := by
          have h1 : (∑ j : Fin (P * c),
              (if (finProdFinEquiv.symm (finProdFinEquiv (p, i))).1 = (finProdFinEquiv.symm j).1 then
                W' (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2 (finProdFinEquiv.symm j).2 else 0) * v j)
              = ∑ j : Fin (P * c),
              (if p = (finProdFinEquiv.symm j).1 then W' i (finProdFinEquiv.symm j).2 else 0) * v j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp
          rw [h1, midSum a c W' v p i]
        have hbias : b' (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2 = b' i := by
          rw [Equiv.symm_apply_apply]
        rw [hsum, hbias]

      have sum_pair_k : ∀ (c0 c1 : ℝ) (x : Fin k → ℝ) (a : ℕ),
          (∑ j : Fin k, (if (j : ℕ) = a then c0 else if (j : ℕ) = a + 1 then c1 else 0) * x j)
            = (if h : a < k then c0 * x ⟨a, h⟩ else 0)
              + (if h : a + 1 < k then c1 * x ⟨a + 1, h⟩ else 0) := by
        intro c0 c1 x a
        have haa : (a : ℕ) ≠ a + 1 := by omega
        have h1a : (a + 1 : ℕ) ≠ a := by omega
        by_cases h0 : a < k
        · by_cases h1 : a + 1 < k
          · rw [dif_pos h0, dif_pos h1]
            have hne : (⟨a, h0⟩ : Fin k) ≠ ⟨a + 1, h1⟩ := by
              intro hh
              have hv := congrArg Fin.val hh
              simp only [Fin.val_mk] at hv
              omega
            have hsub : (∑ j : Fin k,
                  (if (j : ℕ) = a then c0 else if (j : ℕ) = a + 1 then c1 else 0) * x j)
                = ∑ j ∈ ({⟨a, h0⟩, ⟨a + 1, h1⟩} : Finset (Fin k)),
                    (if (j : ℕ) = a then c0 else if (j : ℕ) = a + 1 then c1 else 0) * x j :=
              (Finset.sum_subset (s₁ := ({⟨a, h0⟩, ⟨a + 1, h1⟩} : Finset (Fin k)))
                (s₂ := Finset.univ) (fun j _ => Finset.mem_univ j) (fun j _ hj => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                  obtain ⟨hja, hjb⟩ := hj
                  have h2 : (j : ℕ) ≠ a := fun hh => hja (Fin.ext hh)
                  have h3 : (j : ℕ) ≠ a + 1 := fun hh => hjb (Fin.ext hh)
                  simp [h2, h3])).symm
            rw [hsub, Finset.sum_pair hne]
            simp [haa, h1a]
          · rw [dif_pos h0, dif_neg h1]
            have hsub : (∑ j : Fin k,
                  (if (j : ℕ) = a then c0 else if (j : ℕ) = a + 1 then c1 else 0) * x j)
                = ∑ j ∈ ({⟨a, h0⟩} : Finset (Fin k)),
                    (if (j : ℕ) = a then c0 else if (j : ℕ) = a + 1 then c1 else 0) * x j :=
              (Finset.sum_subset (s₁ := ({⟨a, h0⟩} : Finset (Fin k)))
                (s₂ := Finset.univ) (fun j _ => Finset.mem_univ j) (fun j _ hj => by
                  simp only [Finset.mem_singleton] at hj
                  have h2 : (j : ℕ) ≠ a := fun hh => hj (Fin.ext hh)
                  have h3 : (j : ℕ) ≠ a + 1 := by omega
                  simp [h2, h3])).symm
            rw [hsub, Finset.sum_singleton]
            simp [haa]
        · rw [dif_neg h0, dif_neg (by omega)]
          simp only [add_zero]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have h2 : (j : ℕ) ≠ a := by omega
          have h3 : (j : ℕ) ≠ a + 1 := by omega
          simp [h2, h3]
      have firstAct : ∀ (W1 : Matrix (Fin m) (Fin 2) ℝ) (b1 : Fin m → ℝ) (x : Fin k → ℝ)
          (p : Fin P) (i : Fin m),
          max ((∑ j : Fin k,
              (if (j : ℕ) = 2 * (p : ℕ) then W1 i 0
               else if (j : ℕ) = 2 * (p : ℕ) + 1 then W1 i 1 else 0) * x j)
            + (b1 i + (if 2 * (p : ℕ) < k then 0 else W1 i 0)
              + (if 2 * (p : ℕ) + 1 < k then 0 else W1 i 1))) 0
            = max ((∑ r : Fin 2, W1 i r *
                (if h : 2 * (p : ℕ) + (r : ℕ) < k then
                  x ⟨2 * (p : ℕ) + (r : ℕ), h⟩ else 1)) + b1 i) 0 := by
        intro W1 b1 x p i
        rw [sum_pair_k (W1 i 0) (W1 i 1) x (2 * (p : ℕ))]
        rw [Fin.sum_univ_two]
        by_cases h0 : 2 * (p : ℕ) < k <;> by_cases h1 : 2 * (p : ℕ) + 1 < k <;>
          (simp [h0, h1] ; try (congr 1 ; ring))
      have opN_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
          0 ≤ opNormSpectral A := by
        intro ι κ _ _ A
        unfold opNormSpectral
        exact Real.sSup_nonneg (fun c hc => by
          obtain ⟨x, hx, rfl⟩ := hc
          exact Real.sqrt_nonneg _)
      have ssnp_nonneg : ∀ {a b : ℕ} (W' : Matrix (Fin a) (Fin b) ℝ)
          (Irows : Finset (Finset (Fin a))) (Jcols : Finset (Finset (Fin b))),
          0 ≤ ssnpNorm Irows Jcols W' := by
        intro a b W' Irows Jcols
        unfold ssnpNorm
        exact Real.sSup_nonneg (fun c hc => by
          obtain ⟨I, hI, J, hJ, rfl⟩ := hc
          exact opN_nonneg _)
      have rhoAux_nonneg : ∀ {d Dd : ℕ} (N : Net d Dd) (I0 : Finset (Finset (Fin d))),
          0 ≤ N.rhoAux I0 := by
        intro d Dd N
        induction N with
        | base d' W' b' =>
            intro I0
            exact ssnp_nonneg _ _ _
        | step mm W' b' H'' ih =>
            intro I0
            exact mul_nonneg (ssnp_nonneg _ _ _) (ih _)
      have hmidRho : ∀ {d n : ℕ} (H : Net d n),
          ∃ M : Net (P * d) (Nat.rec (D + 1) (fun _ ih => ih + 1) n),
            ∃ I1 : Finset (Finset (Fin k)),
            (∀ v : Fin (P * d) → ℝ,
              M.eval v = rest.eval (fun q : Fin k =>
                if hq : (q : ℕ) < P then
                  max (H.eval (fun r : Fin d =>
                    v (finProdFinEquiv (⟨(q : ℕ), hq⟩, r)))) 0 else 1)) ∧
            (M.width ≤ max (P * H.width) rest.width) ∧
            (∀ (J : Finset (Finset (Fin (P * d)))) (K : Finset (Finset (Fin d))),
              (∀ J' ∈ J, ∀ p : Fin P,
                (Finset.univ.filter (fun j : Fin d => finProdFinEquiv (p, j) ∈ J')) ∈ K) →
              M.rhoAux J ≤ H.rhoAux K * rest.rhoAux I1) := by
        intro d n H
        induction H with
        | base dd W' b' =>
          let L : Matrix (Fin k) (Fin (P * dd)) ℝ := fun q u =>
            if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then W' 0 (finProdFinEquiv.symm u).2 else 0
          let d : Fin k → ℝ := fun q => if (q : ℕ) < P then b' 0 else 1
          refine ⟨Net.step k L d rest, admissibleIdx L d, ?_, ?_, ?_⟩
          · intro v
            refine congrArg rest.eval (funext fun q => ?_)
            simp only [Net.eval, L, d]
            by_cases hq : (q : ℕ) < P
            · rw [dif_pos hq]
              have hb : (if (q : ℕ) < P then b' 0 else 1) = b' 0 := by rw [if_pos hq]
              have hsum : (∑ u : Fin (P * dd),
                  (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then W' 0 (finProdFinEquiv.symm u).2 else 0) * v u)
                  = ∑ r : Fin dd, W' 0 r * v (finProdFinEquiv (⟨(q : ℕ), hq⟩, r)) :=
                lastSum dd (fun r => W' 0 r) v q hq
              rw [hb, hsum]
            · rw [dif_neg hq]
              have hb : (if (q : ℕ) < P then b' 0 else 1) = 1 := by rw [if_neg hq]
              have hsum0 : (∑ u : Fin (P * dd),
                  (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then W' 0 (finProdFinEquiv.symm u).2 else 0) * v u) = 0 := by
                have hvv : (∑ u : Fin (P * dd),
                    (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then W' 0 (finProdFinEquiv.symm u).2 else 0) * v u)
                    = ∑ u : Fin (P * dd),
                    (if ((finProdFinEquiv.symm u).1 : ℕ) = (q : ℕ) then W' 0 (finProdFinEquiv.symm u).2 else 0)
                      * v (finProdFinEquiv (finProdFinEquiv.symm u)) :=
                  Finset.sum_congr rfl (fun u _ => by rw [Equiv.apply_symm_apply])
                rw [hvv, sum_split dd
                  (fun w : Fin P × Fin dd =>
                    (if (w.1 : ℕ) = (q : ℕ) then W' 0 w.2 else 0) * v (finProdFinEquiv w))]
                refine Finset.sum_eq_zero (fun bb _ => ?_)
                refine Finset.sum_eq_zero (fun r _ => ?_)
                have hbq : ¬ ((bb : ℕ) = (q : ℕ)) := fun h => hq (by rw [← h]; exact bb.isLt)
                simp [hbq]
              rw [hb, hsum0]
              simp
          · rw [stepWidth]
            simp only [Net.width]
            exact max_le (le_trans (Nat.mul_le_mul_left P (le_max_left dd 1)) (le_max_left _ _))
              (le_max_right _ _)
          · intro J K hK
            have hle := (statopia_math_node_618370061_cf236fa8 P m k W b).2.2 P dd k W' b' K J hK
            simp only [Net.rhoAux]
            exact mul_le_mul_of_nonneg_right hle (rhoAux_nonneg _ _)
        | step mm Wm bm H'' ih =>
          obtain ⟨M', I1', hM'eval, hM'width, hM'rho⟩ := ih
          refine ⟨Net.step (P * mm)
            (fun u j => if (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm j).1 then
              Wm (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm j).2 else 0)
            (fun u => bm (finProdFinEquiv.symm u).2) M', I1', ?_, ?_, ?_⟩
          · intro v
            rw [stepEval, hM'eval]
            refine congrArg rest.eval (funext fun q => ?_)
            by_cases hq : (q : ℕ) < P
            · rw [dif_pos hq, dif_pos hq, stepEval]
              refine congrArg (fun x => max x 0) (congrArg H''.eval ?_)
              exact funext fun i => midEval mm _ Wm bm v ⟨(q : ℕ), hq⟩ i
            · rw [dif_neg hq, dif_neg hq]
          · simp only [stepWidth]
            refine max_le (le_trans (Nat.mul_le_mul_left P (le_max_left _ _)) (le_max_left _ _)) ?_
            exact le_trans hM'width
              (max_le (le_trans (Nat.mul_le_mul_left P (le_max_right _ _)) (le_max_left _ _))
                (le_max_right _ _))
          · intro J K hK
            have hcmp := (statopia_math_node_2520867973_7d7a88b7 P mm _ Wm bm).2
            have hproj := (statopia_math_node_2520867973_7d7a88b7 P mm _ Wm bm).1
            simp only [Net.rhoAux]
            refine le_trans (mul_le_mul ?_ ?_ (rhoAux_nonneg _ _) (ssnp_nonneg _ _ _))
              (le_of_eq (mul_assoc _ _ _).symm)
            · exact hcmp K J hK
            · exact hM'rho _ _ (fun J' hJ' p => hproj J' hJ' p)
      obtain ⟨M, I1, hMev, hMw, hMrho⟩ := hmidRho (d := m) (n := B') G'
      have hG'w : G'.width ≤ 20 := by
        have h1 : (Net.step m W b G').width = max 2 G'.width := stepWidth W b G'
        rw [h1] at hGwidth
        exact le_trans (le_max_right 2 G'.width) hGwidth
      let A : Matrix (Fin (P * m)) (Fin k) ℝ := fun u j =>
        if (j : ℕ) = 2 * ((finProdFinEquiv.symm u).1 : ℕ) then W (finProdFinEquiv.symm u).2 0
        else if (j : ℕ) = 2 * ((finProdFinEquiv.symm u).1 : ℕ) + 1 then
          W (finProdFinEquiv.symm u).2 1 else 0
      let c : Fin (P * m) → ℝ := fun u =>
        b (finProdFinEquiv.symm u).2
          + (if 2 * ((finProdFinEquiv.symm u).1 : ℕ) < k then 0
              else W (finProdFinEquiv.symm u).2 0)
          + (if 2 * ((finProdFinEquiv.symm u).1 : ℕ) + 1 < k then 0
              else W (finProdFinEquiv.symm u).2 1)
      have hd : D + (B' + 1) + 1 = Nat.rec (D + 1) (fun _ ih => ih + 1) B' + 1 := by
        rw [natrec_eq]
        omega
      rw [hd]
      refine ⟨Net.step (P * m) A c M, I1, ?_, ?_, ?_⟩
      · intro x
        rw [stepEval, hMev]
        refine congrArg rest.eval (funext fun q => ?_)
        by_cases hq : (q : ℕ) < P
        · rw [dif_pos hq, if_pos hq, stepEval]
          refine congrArg (fun z => max z 0) (congrArg G'.eval (funext fun i => ?_))
          have hfi := firstAct W b x ⟨(q : ℕ), hq⟩ i
          have keyA : A (finProdFinEquiv (⟨(q : ℕ), hq⟩, i))
              = fun (j : Fin k) => if (j : ℕ) = 2 * ((⟨(q : ℕ), hq⟩ : Fin P) : ℕ) then W i 0
                else if (j : ℕ) = 2 * ((⟨(q : ℕ), hq⟩ : Fin P) : ℕ) + 1 then W i 1 else 0 := by
            funext j
            simp only [A, Equiv.symm_apply_apply]
          have keyc : c (finProdFinEquiv (⟨(q : ℕ), hq⟩, i))
              = b i + (if 2 * ((⟨(q : ℕ), hq⟩ : Fin P) : ℕ) < k then 0 else W i 0)
                + (if 2 * ((⟨(q : ℕ), hq⟩ : Fin P) : ℕ) + 1 < k then 0 else W i 1) := by
            simp only [c, Equiv.symm_apply_apply]
          rw [keyA, keyc]
          simpa using hfi
        · rw [dif_neg hq, if_neg hq]
      · rw [stepWidth]
        refine max_le (le_max_left k _) ?_
        refine le_trans hMw (max_le ?_ ?_)
        · exact le_trans
            (le_trans (Nat.mul_le_mul_left P hG'w) (le_max_right rest.width (P * 20)))
            (le_max_right k (max rest.width (P * 20)))
        · exact le_trans (le_max_left rest.width (P * 20)) (le_max_right k (max rest.width (P * 20)))
      · intro I0
        have hproj : ∀ J' ∈ admissibleIdx A c, ∀ p : Fin P,
            (Finset.univ.filter (fun i : Fin m => finProdFinEquiv (p, i) ∈ J'))
              ∈ admissibleIdx W b :=
          fun J' hJ' p =>
            (statopia_math_node_618370061_cf236fa8 P m k W b).1 J' hJ' p
        have htop : ssnpNorm (admissibleIdx A c) I0 A
            ≤ ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W :=
          (statopia_math_node_618370061_cf236fa8 P m k W b).2.1 I0
        have hMle : M.rhoAux (admissibleIdx A c)
            ≤ G'.rhoAux (admissibleIdx W b) * rest.rhoAux I1 :=
          hMrho (admissibleIdx A c) (admissibleIdx W b) hproj
        have hrho' : ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W
            * G'.rhoAux (admissibleIdx W b) ≤ 3 := by
          have hG : (Net.step m W b G').rhoAux {(Finset.univ : Finset (Fin 2))}
              = ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W
                * G'.rhoAux (admissibleIdx W b) := rfl
          rw [← hG]
          simpa only [Net.rho] using hrho
        simp only [Net.rhoAux]
        refine le_trans (mul_le_mul htop hMle (rhoAux_nonneg _ _) (ssnp_nonneg _ _ _)) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrho' (rhoAux_nonneg _ _)
  /- @proof-region region.target-node.session.948597584413d4f6 end -/

end Statlib.Imported

