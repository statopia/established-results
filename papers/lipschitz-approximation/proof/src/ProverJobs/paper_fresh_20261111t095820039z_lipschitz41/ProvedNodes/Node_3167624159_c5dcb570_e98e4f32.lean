import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1518122441_bfefa887_d64cb99e
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_997317451_5b503f98_c6fefe09
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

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
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3167624159_c5dcb570 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (B : ℝ) (hB : 0 < B) (g : (Fin d → ℝ) → ℝ)
    (hg : LNN.holderClass d s B g) (J : ℕ) (hJ : 1 ≤ J) (x : Fin d → ℝ)
    (hx : x ∈ LNN.cube d),
    (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range ((2 ^ J) + 1)),
        LNN.gridWeight d (2 ^ J) τ x *
          (∑ α ∈ (Fintype.piFinset (fun _ : Fin d =>
                Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun α => (∑ j, α j) ≤ Nat.ceil s - 1),
            (LNN.multiDeriv α (LNN.cube d) (fun z => g z / B) (LNN.gridVertex d (2 ^ J) τ) /
                (∏ j, (Nat.factorial (α j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (α j))))
      = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
          d (2 ^ J) (fun z => g z / B) x
        + (∑ r ∈ Finset.Icc 1 (min (Nat.ceil s - 1) d),
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
              r (2 ^ J) (fun z => g z / B) x)
        + (∑ α ∈ (Fintype.piFinset (fun _ : Fin d =>
                Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ Nat.ceil s - 1),
            PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
              (2 ^ J) (fun z => g z / B) α x) := by
  /- @proof-region region.target-node.session.44195ff44969f61a begin -/
  intro d hd s hs B hB g hg J hJ x hx
  set K : ℕ := 2 ^ J with hK
  set u : ℕ := Nat.ceil s - 1 with hu
  set γ : (Fin d → ℝ) → ℝ := fun z => g z / B with hγ
  set S : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)) with hS
  set A : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1)) with hA
  have hLHS : (∑ τ ∈ S, LNN.gridWeight d K τ x *
        (∑ α ∈ A.filter (fun α => (∑ j, α j) ≤ u),
          (LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
              (∏ j, (Nat.factorial (α j) : ℝ))) *
            (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))))
      = ∑ α ∈ A.filter (fun α => (∑ j, α j) ≤ u),
          ∑ τ ∈ S, LNN.gridWeight d K τ x *
            ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                (∏ j, (Nat.factorial (α j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hmz : ∀ v : Fin d → ℝ, LNN.multiDeriv (0 : Fin d → ℕ) (LNN.cube d) γ v = γ v := by
    have key : ∀ l : List (Fin d),
        l.foldr (fun k g => (partialWithin k (LNN.cube d))^[((0 : Fin d → ℕ) k)] g) γ = γ := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ih => simpa [Function.iterate_zero, Pi.zero_apply] using ih
    intro v
    simp only [LNN.multiDeriv]
    rw [key]
  have hgridv : ∀ τ : Fin d → ℕ,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.gridVertex d K τ
        = LNN.gridVertex d K τ := by
    intro τ
    funext j
    rfl
  have h0 : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
        d K γ x
      = ∑ τ ∈ S, LNN.gridWeight d K τ x *
          ((LNN.multiDeriv (0 : Fin d → ℕ) (LNN.cube d) γ (LNN.gridVertex d K τ) /
              (∏ j, (Nat.factorial ((0 : Fin d → ℕ) j) : ℝ))) *
            (∏ j, (x j - LNN.gridVertex d K τ j) ^ ((0 : Fin d → ℕ) j))) := by
    simp [hS,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.gridWeight,
      LNN.gridWeight, LNN.gridVertex, psi, hmz, hgridv]
  have hIcc : (Set.Icc (0 : Fin d → ℝ) 1) = LNN.cube d := by
    ext z
    simp only [LNN.cube, Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies, Pi.le_def,
      forall_and, Pi.zero_apply, Pi.one_apply]
  have hSingle : ∀ k : Fin d, Pi.single k (1 : ℝ) = LNN.stdBasis k := by
    intro k
    funext j
    simp [LNN.stdBasis, Pi.single_apply]
  have hxg : ∀ τ : Fin d → ℕ,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.xGrid K τ
        = LNN.gridVertex d K τ := by
    intro τ
    funext j
    rfl
  have hdl : ∀ (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList l f
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f l := by
    intro l
    induction l with
    | nil => intro f; rfl
    | cons k ks ih =>
        intro f
        simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList,
          List.foldl, hIcc, hSingle]
        exact ih (LNN.partialWithin k (LNN.cube d) f)
  have hmiList : ∀ α : Fin d → ℕ,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α
        = List.flatMap (fun j => List.replicate (α j) j) (List.finRange d) := by
    intro α
    simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList]
  have hrepFold : ∀ (n : ℕ) (i : Fin d) (h : (Fin d → ℝ) → ℝ),
      (List.replicate n i).foldr (fun i g => LNN.partialWithin i (LNN.cube d) g) h
        = (LNN.partialWithin i (LNN.cube d))^[n] h := by
    intro n
    induction n with
    | zero => intro i h; simp [Function.iterate_zero]
    | succ n ih =>
        intro i h
        rw [List.replicate_succ, List.foldr_cons, ih]
        exact (Function.iterate_succ_apply' (LNN.partialWithin i (LNN.cube d)) n h).symm
  have hflatFold : ∀ (l : List (Fin d)) (w : Fin d → ℕ) (h : (Fin d → ℝ) → ℝ),
      (l.flatMap (fun j => List.replicate (w j) j)).foldr
          (fun i g => LNN.partialWithin i (LNN.cube d) g) h
        = l.foldr (fun k g => (LNN.partialWithin k (LNN.cube d))^[w k] g) h := by
    intro l
    induction l with
    | nil => intro w h; simp
    | cons i is ih =>
        intro w h
        simp only [List.flatMap_cons, List.foldr_append, hrepFold, ih, List.foldr_cons]
  have hrevFold : ∀ (l : List (Fin d)) (h : (Fin d → ℝ) → ℝ),
      l.reverse.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) h
        = l.foldr (fun i g => LNN.partialWithin i (LNN.cube d) g) h := by
    intro l h
    exact List.foldl_reverse
  have hCrev : ∀ α : Fin d → ℕ,
      LNN.multiDeriv α (LNN.cube d) γ
        = (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α).reverse.foldl
            (fun h i => LNN.partialWithin i (LNN.cube d) h) γ := by
    intro α
    rw [hmiList α, hrevFold, hflatFold]
    simp only [LNN.multiDeriv]

  have hcontDiff : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) γ (LNN.cube d) := by
    have hg1 : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) g (LNN.cube d) := by
      simpa only [LNN.holderClass, hu] using hg.1
    exact hg1.div_const B
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h1 : 0 < K := by
      have h2 : (0 : ℕ) < 2 ^ J := pow_pos (by norm_num) J
      simpa [hK] using h2
    exact_mod_cast h1
  have hcube : ∀ τ : Fin d → ℕ, τ ∈ S → LNN.gridVertex d K τ ∈ LNN.cube d := by
    intro τ hτ
    have hτle : ∀ j, τ j ≤ K := by
      intro j
      have h2 : τ j ∈ Finset.range (K + 1) := (Fintype.mem_piFinset.1 (hS ▸ hτ)) j
      have h3 : τ j < K + 1 := Finset.mem_range.1 h2
      omega
    simp only [LNN.cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, LNN.gridVertex]
    intro j
    refine ⟨div_nonneg (by positivity) hKpos.le, ?_⟩
    rw [div_le_one hKpos]
    exact_mod_cast hτle j
  have hlenFlat : ∀ (l : List (Fin d)) (w : Fin d → ℕ),
      (l.flatMap (fun j => List.replicate (w j) j)).length = (l.map w).sum := by
    intro l
    induction l with
    | nil => intro w; simp
    | cons i is ih =>
        intro w
        rw [List.flatMap_cons, List.length_append, List.length_replicate, ih]
        simp
  have hsumNodup : ∀ (l : List (Fin d)) (w : Fin d → ℕ), l.Nodup →
      (l.map w).sum = ∑ j ∈ l.toFinset, w j := by
    intro l
    induction l with
    | nil => intro w _; simp
    | cons i is ih =>
        intro w h
        have hni : i ∉ is.toFinset := by
          have h1 : i ∉ is := (List.nodup_cons.1 h).1
          simpa only [List.mem_toFinset] using h1
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hni,
          ih w (List.nodup_cons.1 h).2]
  have hsumFinRange : ∀ α : Fin d → ℕ, ((List.finRange d).map α).sum = ∑ j, α j := by
    intro α
    rw [hsumNodup (List.finRange d) α (List.nodup_finRange d), List.toFinset_finRange]
  have hlenMi : ∀ α : Fin d → ℕ,
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α).reverse.length
        = ∑ j, α j := by
    intro α
    rw [hmiList α, List.length_reverse, hlenFlat, hsumFinRange]
  have hderiv : ∀ α : Fin d → ℕ, (∑ j, α j) ≤ u → ∀ y ∈ LNN.cube d,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList
          (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α) γ y
        = LNN.multiDeriv α (LNN.cube d) γ y := by
    intro α hα y hy
    have hlen : (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α).reverse.length
        ≤ u := by
      rw [hlenMi]
      exact hα
    rw [hdl, hCrev α]
    exact (statopia_math_node_1518122441_bfefa887 d u γ hcontDiff
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α).reverse
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α)
      (List.reverse_perm _) hlen y hy).symm



  have hmid : (∑ r ∈ Finset.Icc 1 (min u d),
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
          r K γ x)
      = ∑ α ∈ A.filter (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d),
          ∑ τ ∈ S, LNN.gridWeight d K τ x *
            ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                (∏ j, (Nat.factorial (α j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))) := by
    simpa only [hK, hu, hγ, hS, hA] using
      statopia_math_node_997317451_5b503f98 d hd s hs B hB g hg J hJ x hx
  have hhigh : (∑ α ∈ A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u),
        PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
          K γ α x)
      = ∑ α ∈ A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u),
          ∑ τ ∈ S, LNN.gridWeight d K τ x *
            ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                (∏ j, (Nat.factorial (α j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))) := by
    refine Finset.sum_congr rfl ?_
    intro α hα
    obtain ⟨hαA, hαd, hαu⟩ := Finset.mem_filter.1 hα
    have hpsi : ∀ t : ℝ,
        PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.psi t
          = LNN.psi t := by
      intro t
      simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.psi,
        LNN.psi, max_comm]
    have hfact : ((∏ j, Nat.factorial (α j) : ℕ) : ℝ)
        = ∏ j, ((Nat.factorial (α j) : ℝ)) := by
      rw [Nat.cast_prod]
    simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.vertIdx,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miFact,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.Psi,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miPow,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.multiDeriv, hS]
    refine Finset.sum_congr rfl ?_
    intro τ hτ
    have hτS : τ ∈ S := hS.symm ▸ hτ
    have hstep : PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList
          (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList α) γ
          (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.xGrid K τ)
        = LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) := by
      rw [hxg τ]
      exact hderiv α hαu _ (hcube τ hτS)
    have hGW : (∏ j,
          PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.psi
            ((K : ℝ) * x j - (τ j : ℝ))) = LNN.gridWeight d K τ x := by
      simp only [hpsi, LNN.gridWeight]
    have hM : (∏ j,
          (x - PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.xGrid K τ) j
            ^ (α j))
        = ∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j) := by
      simp only [hxg τ]
      exact Finset.prod_congr rfl (fun j _ => rfl)
    rw [hstep, hfact, hGW, hM]
    ring
  have hsplit : (∑ α ∈ A.filter (fun α => (∑ j, α j) ≤ u),
          ∑ τ ∈ S, LNN.gridWeight d K τ x *
            ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                (∏ j, (Nat.factorial (α j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))))
      = (∑ τ ∈ S, LNN.gridWeight d K τ x *
          ((LNN.multiDeriv (0 : Fin d → ℕ) (LNN.cube d) γ (LNN.gridVertex d K τ) /
              (∏ j, (Nat.factorial ((0 : Fin d → ℕ) j) : ℝ))) *
            (∏ j, (x j - LNN.gridVertex d K τ j) ^ ((0 : Fin d → ℕ) j))))
        + (∑ α ∈ A.filter (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d),
            ∑ τ ∈ S, LNN.gridWeight d K τ x *
              ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                  (∏ j, (Nat.factorial (α j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j))))
        + (∑ α ∈ A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u),
            ∑ τ ∈ S, LNN.gridWeight d K τ x *
              ((LNN.multiDeriv α (LNN.cube d) γ (LNN.gridVertex d K τ) /
                  (∏ j, (Nat.factorial (α j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d K τ j) ^ (α j)))) := by
    have hA_mem : ∀ α : Fin d → ℕ, α ∈ A ↔ ∀ j, α j ≤ u := by
      intro α
      simp only [hA, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    have hC : A.filter (fun α => (∑ j, α j) ≤ u)
        = insert (0 : Fin d → ℕ)
            ((A.filter (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d))
              ∪ (A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u))) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hαA, hαu⟩
        rcases Nat.eq_zero_or_pos (∑ j, α j) with h0 | hpos
        · left
          funext j
          have hle : α j ≤ ∑ i, α i :=
            Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          exact Nat.eq_zero_of_le_zero (h0 ▸ hle)
        · right
          by_cases hle : (∑ j, α j) ≤ min u d
          · exact Or.inl ⟨hαA, hpos, hle⟩
          · refine Or.inr ⟨hαA, ?_, hαu⟩
            rcases Nat.lt_or_ge d (∑ j, α j) with h | h
            · exact Nat.succ_le_of_lt h
            · exact absurd (le_min hαu h) hle
      · rintro (h0 | ⟨hαA, h1, h2⟩ | ⟨hαA, h1, h2⟩)
        · rw [h0]
          exact ⟨(hA_mem 0).2 (fun j => Nat.zero_le u), by simp⟩
        · exact ⟨hαA, le_trans h2 (min_le_left u d)⟩
        · exact ⟨hαA, h2⟩
    have hnotmem : (0 : Fin d → ℕ) ∉
        (A.filter (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d))
          ∪ (A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u)) := by
      intro hmem
      simp only [Finset.mem_union, Finset.mem_filter] at hmem
      have hzero : (∑ j, (0 : Fin d → ℕ) j) = 0 := by simp
      rcases hmem with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · rw [hzero] at h1
        omega
      · rw [hzero] at h1
        omega
    have hdisj : Disjoint (A.filter (fun α => 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ min u d))
        (A.filter (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Finset.mem_filter] at h1 h2
      have hle : d + 1 ≤ d := le_trans h2.2.1 (le_trans h1.2.2 (min_le_right u d))
      omega
    rw [hC, Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
  rw [hLHS, h0, hmid, hhigh, hsplit]
  /- @proof-region region.target-node.session.44195ff44969f61a end -/

end Statlib.Imported

