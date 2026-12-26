import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_8eb6bebf45e6453b9238

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem clique_class_prior_bridge_330b5575 : ∀ (m k : ℕ) (hm : 2 ≤ k) (hkm : k ≤ m) (μ : ℝ),
    ∃ (C : Finset (Finset (Edge m))) (ν : ↥C → ℝ),
      (∀ s ∈ C, s.card = Nat.choose k 2) ∧
      C.card ≤ Nat.choose m k ∧
      (∀ s : ↥C, 0 ≤ ν s) ∧
      (∑ s : ↥C, ν s = 1) ∧
      (Statlib.Imported.mixtureMeasure m k μ =
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure
          m μ C ν) ∧
      (∀ Δ : (Edge m → ℝ) → ℝ,
        Statlib.Imported.risk m k μ Δ =
          PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.risk
            (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.nullMeasure m)
            (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure
              m μ C ν)
            Δ) := by
  /- @proof-region region.target-node.session.218957d5fd324d83 begin -/
  intro m k hm hkm μ
  classical
  let edgeOfVertexSet : Finset (Fin m) → Finset (Edge m) :=
    fun S => Finset.univ.filter (fun e : Edge m => e.val.1 ∈ S ∧ e.val.2 ∈ S)
  let selectedVertices : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun π => Finset.univ.filter (fun i : Fin m => (π i).val < k)
  let C : Finset (Finset (Edge m)) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin m))).image edgeOfVertexSet
  let N : ℕ := Fintype.card (Equiv.Perm (Fin m))
  let w : Finset (Edge m) → ℕ :=
    fun s => Finset.card
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => (cliqueEdges m k π).toFinset = s))
  let ν : ↥C → ℝ := fun s => (w s.1 : ℝ) / (N : ℝ)
  have hNpos : 0 < N := by
    dsimp only [N]
    rw [Fintype.card_pos_iff]
    exact ⟨Equiv.refl (Fin m)⟩
  have selectedVertices_card : ∀ π : Equiv.Perm (Fin m),
      (selectedVertices π).card = k := by
    intro π
    let U : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
    have himage : (selectedVertices π).image (fun i : Fin m => π i) = U := by
      ext j
      simp only [selectedVertices, U, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        refine ⟨π.symm j, ?_, by simp⟩
        simpa using hj
    have hUcard : U.card = k := by
      let f : Fin k → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
      have hUeq : U = (Finset.univ : Finset (Fin k)).image f := by
        ext j
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.isLt
      rw [hUeq]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (congrArg (fun x : Fin m => x.val) hab)
    rw [← Finset.card_image_of_injective (s := selectedVertices π)
      (f := fun i : Fin m => π i) (fun a b hab => π.injective hab)]
    rw [himage, hUcard]
  have cliqueEdges_eq_edgeOfVertexSet : ∀ π : Equiv.Perm (Fin m),
      (cliqueEdges m k π).toFinset = edgeOfVertexSet (selectedVertices π) := by
    intro π
    ext e
    simp only [Set.mem_toFinset, cliqueEdges, cliqueVertices, Set.mem_setOf_eq,
      edgeOfVertexSet, selectedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hπ_mem_C : ∀ π : Equiv.Perm (Fin m),
      (cliqueEdges m k π).toFinset ∈ C := by
    intro π
    simp only [C, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨selectedVertices π, selectedVertices_card π,
      (cliqueEdges_eq_edgeOfVertexSet π).symm⟩
  have hsumw : ∑ s : ↥C, w s.1 = N := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := C)
      (g := fun π : Equiv.Perm (Fin m) => (cliqueEdges m k π).toFinset)
      (fun π _ => hπ_mem_C π) (fun _ : Equiv.Perm (Fin m) => (1 : ℕ))
    change (∑ s ∈ C.attach, w s.1) = N
    rw [Finset.sum_attach C w]
    simpa [w, N] using h
  have card_edgeOfVertexSet : ∀ S : Finset (Fin m),
      (edgeOfVertexSet S).card = S.card.choose 2 := by
    intro S
    let A : Finset (Fin m × Fin m) :=
      S.offDiag.filter (fun p : Fin m × Fin m => p.1 < p.2)
    let B : Finset (Fin m × Fin m) :=
      S.offDiag.filter (fun p : Fin m × Fin m => ¬ p.1 < p.2)
    have hEA : (edgeOfVertexSet S).card = A.card := by
      refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
      · intro e he
        simp only [edgeOfVertexSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hlt : e.val.1 < e.val.2 := e.property
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt hlt
        simp only [A, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨he.1, he.2, hne⟩, hlt⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_offDiag] at hp
        rcases hp with ⟨hp_off, hlt⟩
        rcases hp_off with ⟨hp1S, hp2S, hne⟩
        refine ⟨⟨p, hlt⟩, ?_, rfl⟩
        simp [edgeOfVertexSet, hp1S, hp2S]
    have hBA : B.card = A.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [B, Finset.mem_filter, Finset.mem_offDiag] at hp
        rcases hp with ⟨hp_off, hnlt⟩
        rcases hp_off with ⟨hp1S, hp2S, hne⟩
        have hlt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm hne)
        simp only [A, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hp2S, hp1S, Ne.symm hne⟩, hlt⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [A, Finset.mem_filter, Finset.mem_offDiag] at hq
        rcases hq with ⟨hq_off, hlt⟩
        rcases hq_off with ⟨hq1S, hq2S, hne⟩
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hq2S, hq1S, Ne.symm hne⟩, not_lt_of_gt hlt⟩
    have hdisj : Disjoint A B := by
      simp only [Finset.disjoint_left, A, B, Finset.mem_filter]
      intro p hA hB
      exact hB.2 hA.2
    have hunion : A ∪ B = S.offDiag := by
      ext p
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      tauto
    have hsplit : S.offDiag.card = A.card + B.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hoff : S.card * S.card - S.card = A.card + A.card := by
      rw [← Finset.offDiag_card S, hsplit, hBA]
    have hprod : S.card * (S.card - 1) = A.card + A.card := by
      have : S.card * (S.card - 1) = S.card * S.card - S.card := by
        cases hS : S.card with
        | zero => simp
        | succ n =>
            simp [Nat.mul_succ]
      rw [this, hoff]
    have hchoose : S.card.choose 2 = S.card * (S.card - 1) / 2 :=
      Nat.choose_two_right S.card
    rw [hEA, hchoose]
    omega
  have hnull_eq : Statlib.Imported.nullMeasure m =
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.nullMeasure m := by
    simp only [Statlib.Imported.nullMeasure,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.nullMeasure]
  have hmix_eq :
      Statlib.Imported.mixtureMeasure m k μ =
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure m μ C ν := by
    let extCond : Finset (Edge m) → Measure (Edge m → ℝ) :=
      fun s => PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m μ s
    have hcond : ∀ π : Equiv.Perm (Fin m),
        Statlib.Imported.conditionalMeasure m k μ π =
          PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure
            m μ ((cliqueEdges m k π).toFinset) := by
      intro π
      simp only [Statlib.Imported.conditionalMeasure,
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure,
        Set.mem_toFinset]
    have hgroup :
        (∑ π : Equiv.Perm (Fin m), extCond ((cliqueEdges m k π).toFinset))
          = ∑ s : ↥C, (w s.1 : ENNReal) • extCond s.1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := C)
        (g := fun π : Equiv.Perm (Fin m) => (cliqueEdges m k π).toFinset)
        (fun π _ => hπ_mem_C π)
        (fun π => extCond ((cliqueEdges m k π).toFinset))
      rw [← hfib]
      calc
        (∑ s ∈ C, ∑ π ∈ Finset.univ.filter
            (fun π : Equiv.Perm (Fin m) => (cliqueEdges m k π).toFinset = s),
            extCond ((cliqueEdges m k π).toFinset))
            = ∑ s ∈ C, (w s : ENNReal) • extCond s := by
              apply Finset.sum_congr rfl
              intro s hs
              have hterm : ∀ π ∈ Finset.univ.filter
                  (fun π : Equiv.Perm (Fin m) => (cliqueEdges m k π).toFinset = s),
                  extCond ((cliqueEdges m k π).toFinset) = extCond s := by
                intro π hπ
                rw [(Finset.mem_filter.mp hπ).2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const]
              exact (Nat.cast_smul_eq_nsmul ENNReal
                (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                  (cliqueEdges m k π).toFinset = s)).card (extCond s)).symm
        _ = ∑ s : ↥C, (w s.1 : ENNReal) • extCond s.1 := by
              rw [← Finset.sum_attach C
                (fun s => (w s : ENNReal) • extCond s)]
              rw [Finset.univ_eq_attach C]
    dsimp only [Statlib.Imported.mixtureMeasure,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure]
    simp_rw [hcond]
    rw [hgroup, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← smul_assoc]
    congr 1
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    change (N : ENNReal)⁻¹ * (w s.1 : ENNReal) = ENNReal.ofReal (ν s)
    dsimp only [ν]
    rw [ENNReal.ofReal_div_of_pos hNR, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  refine ⟨C, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [C, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs
    rcases hs with ⟨S, hS, rfl⟩
    rw [card_edgeOfVertexSet, hS]
  · dsimp only [C]
    calc
      ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).image edgeOfVertexSet).card
          ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card :=
            Finset.card_image_le
      _ = (Finset.univ : Finset (Fin m)).card.choose k :=
            Finset.card_powersetCard k _
      _ = Nat.choose m k := by rw [Finset.card_univ, Fintype.card_fin]
  · intro s
    dsimp only [ν]
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    exact div_nonneg (Nat.cast_nonneg (w s.1)) (le_of_lt hNR)
  · dsimp only [ν]
    calc
      (∑ s : ↥C, (w s.1 : ℝ) / (N : ℝ))
          = (∑ s : ↥C, (w s.1 : ℝ)) / (N : ℝ) := by rw [Finset.sum_div]
      _ = (N : ℝ) / (N : ℝ) := by
            rw [← Nat.cast_sum, hsumw]
      _ = 1 := by
            exact div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  · exact hmix_eq
  · intro Δ
    simp only [Statlib.Imported.risk,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.risk,
      hnull_eq, hmix_eq]
  /- @proof-region region.target-node.session.218957d5fd324d83 end -/

end Statlib.Imported

