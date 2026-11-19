import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1518122441_bfefa887_d64cb99e
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported
open PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_997317451_5b503f98 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (B : ℝ) (hB : 0 < B)
    (g : (Fin d → ℝ) → ℝ) (hg : LNN.holderClass d s B g) (J : ℕ) (hJ : 1 ≤ J)
    (x : Fin d → ℝ) (hx : x ∈ LNN.cube d),
    (∑ r ∈ Finset.Icc 1 (min (Nat.ceil s - 1) d),
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
          r (2 ^ J) (fun z => g z / B) x)
      = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d =>
              Finset.range (Nat.ceil s - 1 + 1))).filter
            (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min (Nat.ceil s - 1) d),
          ∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range ((2 ^ J) + 1)),
            LNN.gridWeight d (2 ^ J) τ x *
              ((LNN.multiDeriv α (LNN.cube d) (fun z => g z / B) (LNN.gridVertex d (2 ^ J) τ) /
                  (∏ j, (Nat.factorial (α j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (α j))) := by
  /- @proof-region region.target-node.session.e5a96667aa7ecdfe begin -/
  intro d hd s hs B hB g hg J hJ x hx
  set K : ℕ := 2 ^ J with hK
  set u : ℕ := Nat.ceil s - 1 with hu
  set γ : (Fin d → ℝ) → ℝ := fun z => g z / B with hγ
  have hγcont : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) γ (LNN.cube d) := by
    have h0 : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) g (LNN.cube d) := hg.1
    simpa only [γ] using h0.div_const B
  have hτ : ∀ (F : (Fin d → ℕ) → ℝ),
      (∑ τ : Fin d → Fin (K + 1), F (fun j => (τ j : ℕ)))
        = ∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)), F τ := by
    intro F
    refine Finset.sum_bij (fun τ (_ : τ ∈ Finset.univ) => fun j => (τ j : ℕ)) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Fintype.mem_piFinset, Finset.mem_range]
      exact fun j => (τ j).isLt
    · intro τ₁ _ τ₂ _ h
      funext j
      exact Fin.ext (congrFun h j)
    · intro α hα
      simp only [Fintype.mem_piFinset, Finset.mem_range] at hα
      exact ⟨fun j => ⟨α j, hα j⟩, Finset.mem_univ _, rfl⟩
    · intro τ _
      rfl
  have hderiv : ∀ (α : Fin d → ℕ), (∑ j, α j) ≤ u → ∀ y : Fin d → ℝ, y ∈ LNN.cube d →
      partialDeriv γ α y = LNN.multiDeriv α (LNN.cube d) γ y := by
    intro α hα y hy
    have hdir : ∀ (i : Fin d) (f : (Fin d → ℝ) → ℝ),
        dirDeriv i f = LNN.partialWithin i (LNN.cube d) f := by
      intro i f
      have hvec : dirVec i = LNN.stdBasis i := by
        funext j
        by_cases h : j = i
        · subst h
          simp [dirVec, LNN.stdBasis]
        · simp [dirVec, LNN.stdBasis, h]
      have hset : (unitCube d : Set (Fin d → ℝ)) = LNN.cube d := by
        ext z
        simp [unitCube, LNN.cube]
        first
          | exact Iff.rfl
          | exact ⟨fun h => ⟨fun i => h.1 i, fun i => h.2 i⟩,
              fun h => ⟨fun i => h.1 i, fun i => h.2 i⟩⟩
      funext z
      simp only [dirDeriv, LNN.partialWithin, hvec, hset]
    have hiter : ∀ (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ),
        iterDirDeriv l f = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f l := by
      intro l
      induction l with
      | nil => intro f; rfl
      | cons i l ih =>
        intro f
        simp only [iterDirDeriv, ih, hdir, List.foldl_cons]
    have hrep : ∀ (n : ℕ) (i : Fin d) (h : (Fin d → ℝ) → ℝ),
        (List.replicate n i).foldr (fun i h => LNN.partialWithin i (LNN.cube d) h) h
          = (LNN.partialWithin i (LNN.cube d))^[n] h := by
      intro n
      induction n with
      | zero => intro i h; rfl
      | succ n ih =>
        intro i h
        rw [List.replicate_succ, List.foldr_cons, ih]
        simp only [Function.iterate_succ_apply']
    have hgen : ∀ (L : List (Fin d)) (w : Fin d → ℕ) (h : (Fin d → ℝ) → ℝ),
        L.foldr (fun k g => (LNN.partialWithin k (LNN.cube d))^[w k] g) h
          = (List.flatMap (fun i => List.replicate (w i) i) L).foldr
              (fun i g => LNN.partialWithin i (LNN.cube d) g) h := by
      intro L
      induction L with
      | nil => intro w h; rfl
      | cons k L ih =>
        intro w h
        simp only [List.foldr_cons, ih, List.flatMap_cons, List.foldr_append, hrep]
    have hfl : ∀ (l : List (Fin d)) (h : (Fin d → ℝ) → ℝ),
        l.foldr (fun i g => LNN.partialWithin i (LNN.cube d) g) h
          = l.reverse.foldl (fun g i => LNN.partialWithin i (LNN.cube d) g) h := by
      intro l
      induction l with
      | nil => intro h; rfl
      | cons i l ih =>
        intro h
        rw [List.foldr_cons, ih, List.reverse_cons, List.foldl_append]
        rfl
    have hmidx : midxDirs α = List.flatMap (fun i => List.replicate (α i) i) (List.finRange d) := by
      simp only [midxDirs, List.ofFn_eq_map]
      rw [show List.map (fun j : Fin d => j) (List.finRange d) = List.finRange d from
        List.map_id _]
    have hlen_aux : ∀ (L : List (Fin d)),
        (List.flatMap (fun i => List.replicate (α i) i) L).length = (L.map α).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons k L ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih,
          List.map_cons, List.sum_cons]
    have hlen : (midxDirs α).length ≤ u := by
      rw [hmidx, hlen_aux, ← List.ofFn_eq_map, List.sum_ofFn]
      exact hα
    have hpkg : partialDeriv γ α y
        = List.foldl (fun g i => LNN.partialWithin i (LNN.cube d) g) γ (midxDirs α) y := by
      rw [partialDeriv, hiter]
    have hmd : LNN.multiDeriv α (LNN.cube d) γ y
        = List.foldl (fun g i => LNN.partialWithin i (LNN.cube d) g) γ (midxDirs α).reverse y := by
      unfold LNN.multiDeriv
      rw [hgen (List.finRange d) α γ, hfl, ← hmidx]
    rw [hpkg, hmd]
    exact statopia_math_node_1518122441_bfefa887 d u γ hγcont (midxDirs α) (midxDirs α).reverse
      (List.reverse_perm (midxDirs α)).symm hlen y hy
  have hK2 : 2 ≤ K := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hJ
    simpa using h
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h : (0 : ℕ) < K := by omega
    exact_mod_cast h
  have hstep : ∀ (α : Fin d → ℕ), (∑ j, α j) ≤ u →
      TKalpha K γ α x
        = ∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
            LNN.gridWeight d K τ x *
              ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                  (∏ j, (Nat.factorial (α j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))) := by
    intro α hα
    have hpsi : ∀ t : ℝ,
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.psi t
          = LNN.psi t := by
      have hrelu : ∀ s : ℝ, relu s = max 0 s := by
        intro s
        simp only [relu, max_def] <;> split_ifs <;> linarith
      intro t
      simp only [PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.psi,
        LNN.psi, hrelu]
    rw [← hτ (fun τ => LNN.gridWeight d K τ x *
      ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
          (∏ j, (Nat.factorial (α j) : ℝ))) *
        (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))))]
    simp only [TKalpha, PsiK, monomial, midxFact]
    apply Finset.sum_congr rfl
    intro τ _
    have hpt : gridPt K (fun j => (τ j : ℕ)) ∈ LNN.cube d := by
      intro j _
      have h1 : (0 : ℝ) ≤ ((τ j : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : ((τ j : ℕ) : ℝ) ≤ (K : ℝ) := by
        have h3 : (τ j : ℕ) ≤ K := by
          have h4 := (τ j).isLt
          omega
        exact_mod_cast h3
      exact ⟨div_nonneg h1 (le_of_lt hKpos), (div_le_one hKpos).mpr h2⟩
    have hder : partialDeriv γ α (gridPt K (fun j => (τ j : ℕ)))
        = LNN.multiDeriv α (LNN.cube d) γ (gridPt K (fun j => (τ j : ℕ))) :=
      hderiv α hα _ hpt
    rw [hder]
    have harg : gridPt K (fun i => (τ i : ℕ)) = LNN.gridVertex d K (fun i => (τ i : ℕ)) := by
      funext j
      rfl
    have hprod : (∏ j, (x - gridPt K (fun i => (τ i : ℕ))) j ^ (α j))
        = ∏ j, (x j - LNN.gridVertex d K (fun i => (τ i : ℕ)) j) ^ (α j) := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : (x - gridPt K (fun i => (τ i : ℕ))) j
          = x j - LNN.gridVertex d K (fun i => (τ i : ℕ)) j := by
        show x j - gridPt K (fun i => (τ i : ℕ)) j
            = x j - LNN.gridVertex d K (fun i => (τ i : ℕ)) j
        rw [harg]
      rw [hj]
    rw [hprod, harg]
    simp only [PsiK, midxFact, Nat.cast_prod, LNN.gridWeight, hpsi]
    ring
  have hTKr : ∀ r : ℕ,
      TKr r K γ x
        = ∑ a : Fin d → Fin (r + 1),
            (if ∑ j, (a j : ℕ) = r then TKalpha K γ (fun j => (a j : ℕ)) x else 0) := by
    intro r
    simp only [TKr, midxNorm]
  have hA : ∀ (G : (Fin d → ℕ) → ℝ) (r : ℕ), r ≤ u →
      (∑ a : Fin d → Fin (r + 1),
          (if ∑ j, (a j : ℕ) = r then G (fun j => (a j : ℕ)) else 0))
        = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
              (fun α => ∑ j, α j = r), G α := by
    intro G r hr
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => fun j => (a j : ℕ)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
      exact ⟨fun j => by have := (a j).isLt; omega, ha.2⟩
    · intro a₁ _ a₂ _ h
      funext j
      exact Fin.ext (congrFun h j)
    · intro α hα
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα
      have hαr : ∀ j, α j ≤ r := by
        intro j
        have hle : α j ≤ ∑ i, α i :=
          Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      refine ⟨fun j => ⟨α j, by have := hαr j; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hα.2
      · rfl
    · intro a _
      rfl
  have hB : ∀ (G : (Fin d → ℕ) → ℝ),
      (∑ r ∈ Finset.Icc 1 (min u d),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
                  (fun α => ∑ j, α j = r), G α)
        = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
              (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d), G α := by
    intro G
    have hcollapse : ∀ (α : Fin d → ℕ),
        (∑ r ∈ Finset.Icc 1 (min u d),
            (if ∑ j, α j = r ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0))
          = (if 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0) := by
      intro α
      by_cases hc : 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d
      · have hmem : (∑ j, α j) ∈ Finset.Icc 1 (min u d) := Finset.mem_Icc.mpr hc
        have hsum : (∑ r ∈ Finset.Icc 1 (min u d),
            (if ∑ j, α j = r ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0))
            = (if ∑ j, α j = ∑ j, α j ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then
                G α else 0) := by
          refine Finset.sum_eq_single (∑ j, α j) ?_ ?_
          · intro r _ hne
            rw [if_neg]
            rintro ⟨h1, -⟩
            exact hne h1.symm
          · intro hnot
            exact absurd hmem hnot
        rw [hsum, if_pos ⟨rfl, hc⟩, if_pos hc]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero ?_
        intro r _
        rw [if_neg]
        rintro ⟨-, hc'⟩
        exact hc hc'
    calc (∑ r ∈ Finset.Icc 1 (min u d),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
                  (fun α => ∑ j, α j = r), G α)
        = ∑ r ∈ Finset.Icc 1 (min u d),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
                  (fun α => ∑ j, α j = r ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d), G α := by
          apply Finset.sum_congr rfl
          intro r hr
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext α
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hr2 : r ≤ min u d := (Finset.mem_Icc.mp hr).2
            exact ⟨h1, h2, by omega, by omega⟩
          · rintro ⟨h1, h2, -⟩
            exact ⟨h1, h2⟩
      _ = ∑ r ∈ Finset.Icc 1 (min u d),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))),
            (if ∑ j, α j = r ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_filter]
      _ = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))),
            ∑ r ∈ Finset.Icc 1 (min u d),
              (if ∑ j, α j = r ∧ 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0) :=
          Finset.sum_comm
      _ = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))),
            (if 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d then G α else 0) := by
          apply Finset.sum_congr rfl
          intro α _
          exact hcollapse α
      _ = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
              (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d), G α := by
          rw [Finset.sum_filter]
  have hreindex : ∀ (G : (Fin d → ℕ) → ℝ),
      (∑ r ∈ Finset.Icc 1 (min u d),
          ∑ a : Fin d → Fin (r + 1),
            (if ∑ j, (a j : ℕ) = r then G (fun j => (a j : ℕ)) else 0))
        = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
              (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d), G α := by
    intro G
    rw [Finset.sum_congr rfl (fun r hr =>
      hA G r (le_trans (Finset.mem_Icc.mp hr).2 (min_le_left u d)))]
    exact hB G
  have key : (∑ r ∈ Finset.Icc 1 (min u d),
        ∑ a : Fin d → Fin (r + 1),
          (if ∑ j, (a j : ℕ) = r then TKalpha K γ (fun j => (a j : ℕ)) x else 0))
      = ∑ α ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
            (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d),
          ∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
            LNN.gridWeight d K τ x *
              ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                  (∏ j, (Nat.factorial (α j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))) := by
    rw [hreindex (fun α => TKalpha K γ α x)]
    apply Finset.sum_congr rfl
    intro α hα
    exact hstep α (le_trans (Finset.mem_filter.mp hα).2.2 (min_le_left u d))
  calc (∑ r ∈ Finset.Icc 1 (min u d), TKr r K γ x)
      = ∑ r ∈ Finset.Icc 1 (min u d),
          ∑ a : Fin d → Fin (r + 1),
            (if ∑ j, (a j : ℕ) = r then TKalpha K γ (fun j => (a j : ℕ)) x else 0) := by
        exact Finset.sum_congr rfl (fun r _ => hTKr r)
    _ = _ := key
  /- @proof-region region.target-node.session.e5a96667aa7ecdfe end -/

end Statlib.Imported

