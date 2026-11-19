import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2383519326_7fc8ffa8_c30c7f69
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3361588898_b8fc09a4_02ee19ea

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
theorem statopia_math_node_262468944_cd2cc80d : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f),
    (∀ (ρ : Fin d → ℕ) (i : Fin d), (∑ j : Fin d, ρ j) + 1 ≤ holderOrder s →
      ∀ y ∈ unitCube d,
        coordDerivWithin i (partialDeriv ρ f) y
          = partialDeriv (ρ + Pi.single i (1 : ℕ)) f y) ∧
    (∀ (ρ : Fin d → ℕ) (i : Fin d), (∑ j : Fin d, ρ j) + 1 < holderOrder s →
      DifferentiableOn ℝ (coordDerivWithin i (partialDeriv ρ f)) (unitCube d)) ∧
    (∀ (ρ : Fin d → ℕ) (i : Fin d), (∑ j : Fin d, ρ j) + 1 ≤ holderOrder s →
      ∀ y ∈ unitCube d,
        ContinuousWithinAt (coordDerivWithin i (partialDeriv ρ f)) (unitCube d) y) := by
  /- @proof-region region.target-node.session.dee25366a710e738 begin -/
  intro d hd s hs f hf
  obtain ⟨hfdiff, hfsup, hfhold⟩ := hf
  obtain ⟨hsuf, hlen, hadd⟩ := statopia_math_node_2383519326_7fc8ffa8 d hd
  have hsingle_sum : ∀ i : Fin d, (∑ k, (Pi.single i (1:ℕ) : Fin d → ℕ) k) = 1 := by
    intro i
    have h : (∑ k, (Pi.single i (1:ℕ) : Fin d → ℕ) k)
        = (Pi.single i (1:ℕ) : Fin d → ℕ) i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h, Pi.single_eq_same]
  have hdsingle : ∀ i : Fin d, dirList (Pi.single i (1:ℕ)) = [i] := by
    intro i
    have hlen1 : (dirList (Pi.single i (1:ℕ))).length = 1 := by
      rw [hlen, hsingle_sum i]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
    have hai : a = i := by
      have hmem : a ∈ dirList (Pi.single i (1:ℕ)) := by
        rw [ha]
        exact List.mem_singleton_self a
      rw [dirList] at hmem
      obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp hmem
      rw [List.mem_map] at hl
      obtain ⟨k, _, hkl⟩ := hl
      rw [← hkl, List.mem_replicate] at hal
      obtain ⟨hne, hak⟩ := hal
      have hki : k = i := by
        by_contra hc
        have h0 : (Pi.single i (1:ℕ) : Fin d → ℕ) k = 0 := by rw [Pi.single_eq_of_ne hc]
        exact hne h0
      rw [hak, hki]
    rw [ha, hai]
  have hsum_add : ∀ (u : Fin d → ℕ) (i : Fin d),
      (∑ k, (u + (Pi.single i (1:ℕ) : Fin d → ℕ)) k) = (∑ k, u k) + 1 := by
    intro u i
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle_sum i]
  have hsum_sub : ∀ (u : Fin d → ℕ) (j : Fin d), u j ≠ 0 →
      (∑ k, (u - (Pi.single j (1:ℕ) : Fin d → ℕ)) k) = (∑ k, u k) - 1 := by
    intro u j hj
    have hcomp : (u - (Pi.single j (1:ℕ) : Fin d → ℕ)) + (Pi.single j (1:ℕ) : Fin d → ℕ) = u := by
      funext p
      by_cases hp : p = j
      · subst hp
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.add_apply, Pi.sub_apply]
        rw [Pi.single_eq_of_ne hp]
        simp
    have h1 : (∑ k, (u - (Pi.single j (1:ℕ) : Fin d → ℕ)) k) + 1 = ∑ k, u k := by
      have h2 : (∑ k, (u - (Pi.single j (1:ℕ) : Fin d → ℕ)) k) + 1
          = ∑ k, ((u - (Pi.single j (1:ℕ) : Fin d → ℕ)) + (Pi.single j (1:ℕ) : Fin d → ℕ)) k := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle_sum j]
      rw [h2, hcomp]
    omega
  have hcaseA : ∀ (u : Fin d → ℕ) (i : Fin d), (∀ p : Fin d, u p ≠ 0 → i ≤ p) →
      ∀ y, coordDerivWithin i (partialDeriv u f) y
        = partialDeriv (u + Pi.single i (1:ℕ)) f y := by
    intro u i hu y
    have hdir : dirList (u + Pi.single i (1:ℕ)) = i :: dirList u := by
      have hs1 := hadd (Pi.single i (1:ℕ)) u (fun a b ha hb => by
        have hai : a = i := by
          by_contra hc
          have h0 : (Pi.single i (1:ℕ) : Fin d → ℕ) a = 0 := by rw [Pi.single_eq_of_ne hc]
          exact ha h0
        rw [hai]
        exact hu b hb)
      rw [hdsingle i, List.singleton_append] at hs1
      rwa [add_comm (Pi.single i (1:ℕ)) u] at hs1
    simp only [partialDeriv, hdir, List.foldr_cons]
  have hExp_pos : 0 < holderExp s := by
    have hceil_lt : ((Int.ceil s : ℤ) : ℝ) - 1 < s := by
      have h : (Int.ceil s - 1 : ℤ) < Int.ceil s := by omega
      have h2 : ((Int.ceil s - 1 : ℤ) : ℝ) < s := Int.lt_ceil.mp h
      push_cast at h2
      linarith
    have hceil_nonneg : (0:ℤ) ≤ Int.ceil s - 1 := by
      have h : (0:ℤ) < Int.ceil s := by
        rw [Int.lt_ceil]
        simpa using hs
      omega
    have hu_eq : (holderOrder s : ℝ) = ((Int.ceil s : ℤ) : ℝ) - 1 := by
      unfold holderOrder
      have h2 : ((Int.ceil s - 1).toNat : ℤ) = Int.ceil s - 1 :=
        Int.toNat_of_nonneg hceil_nonneg
      calc (((Int.ceil s - 1).toNat : ℕ) : ℝ) = ((((Int.ceil s - 1).toNat : ℤ)) : ℝ) := by
            push_cast
            ring
        _ = ((Int.ceil s - 1 : ℤ) : ℝ) := by rw [h2]
        _ = ((Int.ceil s : ℤ) : ℝ) - 1 := by
            push_cast
            ring
    have := hceil_lt
    unfold holderExp
    rw [hu_eq]
    linarith
  have hcont : ∀ (w : Fin d → ℕ), (∑ k, w k) ≤ holderOrder s → ∀ y ∈ unitCube d,
      ContinuousWithinAt (partialDeriv w f) (unitCube d) y := by
    intro w hw y hy
    rcases lt_or_eq_of_le hw with hlt | heq
    · exact ((hfdiff w hlt) y hy).continuousWithinAt
    · have hβ : 0 ≤ holderExp s := le_of_lt hExp_pos
      have hbound : ∀ z ∈ unitCube d,
          |partialDeriv w f z - partialDeriv w f y|
            ≤ Real.rpow (euclidNorm (z - y)) (holderExp s) := by
        intro z hz
        exact hfhold w heq z hz y hy
      have hnormcont : Continuous (fun x : Fin d → ℝ => euclidNorm x) := by
        show Continuous (fun x : Fin d → ℝ => Real.sqrt (∑ k, (x k) ^ 2))
        exact Real.continuous_sqrt.comp (by fun_prop)
      have htend : Filter.Tendsto
          (fun z : Fin d → ℝ => Real.rpow (euclidNorm (z - y)) (holderExp s))
          (nhdsWithin y (unitCube d)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun z : Fin d → ℝ => z - y) (nhdsWithin y (unitCube d))
            (nhds 0) := by
          have hc : Continuous fun z : Fin d → ℝ => z - y := continuous_id.sub continuous_const
          simpa using (hc.continuousAt (x := y)).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun z : Fin d → ℝ => euclidNorm (z - y))
            (nhdsWithin y (unitCube d)) (nhds 0) := by
          have h0 : euclidNorm (0 : Fin d → ℝ) = 0 := by
            show Real.sqrt (∑ k, ((0 : Fin d → ℝ) k) ^ 2) = 0
            simp
          have h3 := (hnormcont.continuousAt (x := (0 : Fin d → ℝ))).tendsto.comp h1
          simpa [h0] using h3
        have h4 : Filter.Tendsto (fun t : ℝ => Real.rpow t (holderExp s)) (nhds 0) (nhds 0) := by
          have h5 := (Real.continuousAt_rpow_const 0 (holderExp s) (Or.inr hβ)).tendsto
          simpa [Real.zero_rpow hExp_pos.ne'] using h5
        exact h4.comp h2
      show Filter.Tendsto (partialDeriv w f) (nhdsWithin y (unitCube d))
        (nhds (partialDeriv w f y))
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδp⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
      refine ⟨δ, hδ, ?_⟩
      intro z hz hzd
      have h1 := hδp hz hzd
      rw [Real.dist_eq] at h1
      have hnn : (0:ℝ) ≤ euclidNorm (z - y) := by
        show (0:ℝ) ≤ Real.sqrt (∑ k, ((z - y) k) ^ 2)
        exact Real.sqrt_nonneg _
      have hnn2 : (0:ℝ) ≤ (euclidNorm (z - y)).rpow (holderExp s) := Real.rpow_nonneg hnn _
      rw [sub_zero, abs_of_nonneg hnn2] at h1
      rw [Real.dist_eq]
      calc |partialDeriv w f z - partialDeriv w f y|
          ≤ Real.rpow (euclidNorm (z - y)) (holderExp s) := hbound z hz
        _ < ε := h1
  have key : ∀ (m : ℕ) (ρ : Fin d → ℕ) (i : Fin d), (∑ k, ρ k) = m →
      (((∑ k, ρ k) + 1 ≤ holderOrder s) → ∀ y ∈ unitCube d,
        coordDerivWithin i (partialDeriv ρ f) y
          = partialDeriv (ρ + Pi.single i (1:ℕ)) f y) ∧
      (((∑ k, ρ k) + 1 < holderOrder s) →
        DifferentiableOn ℝ (coordDerivWithin i (partialDeriv ρ f)) (unitCube d)) ∧
      (((∑ k, ρ k) + 1 ≤ holderOrder s) → ∀ y ∈ unitCube d,
        ContinuousWithinAt (coordDerivWithin i (partialDeriv ρ f)) (unitCube d) y) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH ρ i hρ
    have hident : ((∑ k, ρ k) + 1 ≤ holderOrder s) → ∀ y ∈ unitCube d,
        coordDerivWithin i (partialDeriv ρ f) y
          = partialDeriv (ρ + Pi.single i (1:ℕ)) f y := by
      intro hord y hy
      by_cases hA : ∀ p : Fin d, ρ p ≠ 0 → i ≤ p
      · exact hcaseA ρ i hA y
      · push_neg at hA
        obtain ⟨p0, hp0ne, hp0i⟩ := hA
        have hp0lt : p0 < i := hp0i
        set S := Finset.univ.filter (fun p : Fin d => ρ p ≠ 0) with hS
        have hSne : S.Nonempty := ⟨p0, by simp [hS, hp0ne]⟩
        set j := S.min' hSne with hj
        have hjmem : j ∈ S := by
          rw [hj]
          exact Finset.min'_mem S hSne
        have hjne : ρ j ≠ 0 := by simpa [hS] using hjmem
        have hjle : ∀ p : Fin d, ρ p ≠ 0 → j ≤ p := by
          intro p hp
          have hpS : p ∈ S := by
            rw [hS]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hp
          rw [hj]
          exact Finset.min'_le S p hpS
        have hji : j < i := lt_of_le_of_lt (hjle p0 hp0ne) hp0lt
        set σ := ρ - (Pi.single j (1:ℕ) : Fin d → ℕ) with hσ
        have hρ_eq : σ + (Pi.single j (1:ℕ) : Fin d → ℕ) = ρ := by
          funext p
          by_cases hp : p = j
          · subst hp
            simp only [hσ, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
            omega
          · simp only [hσ, Pi.add_apply, Pi.sub_apply]
            rw [Pi.single_eq_of_ne hp]
            simp
        have hσ1 : (∑ k, σ k) + 1 = m := by
          rw [← hsum_add σ j, hρ_eq, hρ]
        have hσlt : (∑ k, σ k) < m := by omega
        have hordσ : (∑ k, σ k) + 1 ≤ holderOrder s := by omega
        have hltσ : (∑ k, σ k) + 1 < holderOrder s := by omega
        have hIH_i := IH (∑ k, σ k) hσlt σ i rfl
        have hIH_j := IH (∑ k, σ k) hσlt σ j rfl
        have hjmin : ∀ p : Fin d, (σ + (Pi.single i (1:ℕ) : Fin d → ℕ)) p ≠ 0 → j ≤ p := by
          intro p hp
          have hσp : σ p ≤ ρ p := by
            rw [hσ]
            simp only [Pi.sub_apply]
            exact Nat.sub_le _ _
          have hne : σ p ≠ 0 ∨ (Pi.single i (1:ℕ) : Fin d → ℕ) p ≠ 0 := by
            by_contra hc
            push_neg at hc
            exact hp (by simp only [Pi.add_apply]; omega)
          rcases hne with h1 | h1
          · exact hjle p (by omega)
          · have hpi : p = i := by
              by_contra hc
              exact h1 (by rw [Pi.single_eq_of_ne hc])
            rw [hpi]
            exact le_of_lt hji
        have hcase : ∀ M : List (Fin d), M <:+ [i] → M = [] ∨ M = [i] := by
          intro M hM
          obtain ⟨l, hl⟩ := hM
          cases l with
          | nil => right; simpa using hl
          | cons a l' =>
              rw [List.cons_append] at hl
              have hnil : l' ++ M = [] := by
                injection hl with h1 h2
              left
              exact (List.append_eq_nil_iff.mp hnil).2
        have hfe : ∀ z ∈ unitCube d,
            coordDerivWithin j (coordDerivWithin i (partialDeriv σ f)) z
              = coordDerivWithin j (partialDeriv (σ + Pi.single i (1:ℕ)) f) z := by
          intro z hz
          have hfe' : fderivWithin ℝ (coordDerivWithin i (partialDeriv σ f)) (unitCube d) z
              = fderivWithin ℝ (partialDeriv (σ + Pi.single i (1:ℕ)) f) (unitCube d) z :=
            Filter.EventuallyEq.fderivWithin_eq_of_mem
              (Filter.eventually_of_mem self_mem_nhdsWithin
                (fun w hw => hIH_i.1 hordσ w hw)) hz
          simp only [coordDerivWithin]
          rw [hfe']
        have hK1 : ∀ (M : List (Fin d)), M <:+ [i] → ∀ y ∈ unitCube d,
            DifferentiableWithinAt ℝ (List.foldr coordDerivWithin (partialDeriv σ f) M)
              (unitCube d) y := by
          intro M hM y hy
          rcases hcase M hM with rfl | rfl
          · exact (hfdiff σ (by omega)) y hy
          · exact hIH_i.2.1 (by omega) y hy
        have hK2 : ∀ (M : List (Fin d)), M <:+ [i] → M.length < ([i] : List (Fin d)).length →
            ∀ y ∈ unitCube d,
            DifferentiableWithinAt ℝ
              (coordDerivWithin j (List.foldr coordDerivWithin (partialDeriv σ f) M))
              (unitCube d) y := by
          intro M hM hlen' y hy
          rcases hcase M hM with rfl | rfl
          · exact hIH_j.2.1 (by omega) y hy
          · exact absurd hlen' (lt_irrefl _)
        have hK3 : ∀ (M : List (Fin d)) (j' : Fin d), (j' :: M) <:+ [i] → ∀ y ∈ unitCube d,
            ContinuousWithinAt
              (coordDerivWithin j (coordDerivWithin j'
                (List.foldr coordDerivWithin (partialDeriv σ f) M))) (unitCube d) y := by
          intro M j' hM y hy
          rcases hcase (j' :: M) hM with hnil | hcons
          · exact absurd hnil (by simp)
          · have hj' : j' = i := by
              injection hcons with h1 h2
            have hMe : M = [] := by
              injection hcons with h1 h2
            rw [hj', hMe]
            have hgoal : ∀ z ∈ unitCube d,
                coordDerivWithin j (coordDerivWithin i (partialDeriv σ f)) z
                  = partialDeriv ((σ + Pi.single i (1:ℕ)) + (Pi.single j (1:ℕ) : Fin d → ℕ)) f z := by
              intro z hz
              rw [hfe z hz]
              exact hcaseA (σ + Pi.single i (1:ℕ)) j hjmin z
            have hsum_goal : (∑ k, ((σ + (Pi.single i (1:ℕ) : Fin d → ℕ))
                + (Pi.single j (1:ℕ) : Fin d → ℕ)) k) ≤ holderOrder s := by
              rw [hsum_add (σ + (Pi.single i (1:ℕ) : Fin d → ℕ)) j, hsum_add σ i]
              omega
            exact (hcont ((σ + (Pi.single i (1:ℕ) : Fin d → ℕ))
              + (Pi.single j (1:ℕ) : Fin d → ℕ)) hsum_goal y hy).congr hgoal (hgoal y hy)
        have hdirρ : dirList ρ = j :: dirList σ := by
          have hs1 := hadd (Pi.single j (1:ℕ)) σ (fun a b ha hb => by
            have haj : a = j := by
              by_contra hc
              have h0 : (Pi.single j (1:ℕ) : Fin d → ℕ) a = 0 := by rw [Pi.single_eq_of_ne hc]
              exact ha h0
            rw [haj]
            have hσb : σ b ≤ ρ b := by
              rw [hσ]
              simp only [Pi.sub_apply]
              exact Nat.sub_le _ _
            exact hjle b (by omega))
          rw [hdsingle j, List.singleton_append] at hs1
          rwa [add_comm (Pi.single j (1:ℕ)) σ, hρ_eq] at hs1
        have hcomm2 : (σ + (Pi.single i (1:ℕ) : Fin d → ℕ)) + (Pi.single j (1:ℕ) : Fin d → ℕ)
            = ρ + Pi.single i (1:ℕ) := by
          funext p
          have hp : σ p + (Pi.single j (1:ℕ) : Fin d → ℕ) p = ρ p := by
            have h2 := congrFun hρ_eq p
            simpa only [Pi.add_apply] using h2
          simp only [Pi.add_apply]
          omega
        have hdirρi : dirList (ρ + Pi.single i (1:ℕ)) = j :: dirList (σ + Pi.single i (1:ℕ)) := by
          have hs1 := hadd (Pi.single j (1:ℕ)) (σ + Pi.single i (1:ℕ)) (fun a b ha hb => by
            have haj : a = j := by
              by_contra hc
              have h0 : (Pi.single j (1:ℕ) : Fin d → ℕ) a = 0 := by rw [Pi.single_eq_of_ne hc]
              exact ha h0
            rw [haj]
            exact hjmin b hb)
          rw [hdsingle j, List.singleton_append] at hs1
          have harg : (Pi.single j (1:ℕ) : Fin d → ℕ) + (σ + (Pi.single i (1:ℕ) : Fin d → ℕ))
              = ρ + Pi.single i (1:ℕ) := by
            funext p
            have hpj : σ p + (Pi.single j (1:ℕ) : Fin d → ℕ) p = ρ p := by
              have h2 := congrFun hρ_eq p
              simpa only [Pi.add_apply] using h2
            simp only [Pi.add_apply]
            omega
          rw [harg] at hs1
          exact hs1
        have hK := statopia_math_node_3361588898_b8fc09a4 d hd (partialDeriv σ f) j [i] hK1 hK2 hK3 y hy
        have hstep1 : coordDerivWithin i (partialDeriv ρ f) y
            = coordDerivWithin i (coordDerivWithin j (partialDeriv σ f)) y := by
          simp only [partialDeriv, hdirρ, List.foldr_cons]
        calc coordDerivWithin i (partialDeriv ρ f) y
            = coordDerivWithin i (coordDerivWithin j (partialDeriv σ f)) y := hstep1
          _ = coordDerivWithin j (coordDerivWithin i (partialDeriv σ f)) y := hK.symm
          _ = coordDerivWithin j (partialDeriv (σ + Pi.single i (1:ℕ)) f) y := hfe y hy
          _ = partialDeriv ((σ + Pi.single i (1:ℕ)) + Pi.single j (1:ℕ)) f y := hcaseA _ j hjmin y
          _ = partialDeriv (ρ + Pi.single i (1:ℕ)) f y := by rw [hcomm2]
    refine ⟨hident, ?_, ?_⟩
    · intro hlt
      exact DifferentiableOn.congr
        (hfdiff (ρ + Pi.single i (1:ℕ)) (by rw [hsum_add ρ i]; omega))
        (fun x hx => hident (le_of_lt hlt) x hx)
    · intro hle y hy
      exact ContinuousWithinAt.congr
        (hcont (ρ + Pi.single i (1:ℕ)) (by rw [hsum_add ρ i]; omega) y hy)
        (fun z hz => hident hle z hz) (hident hle y hy)
  refine ⟨?_, ?_, ?_⟩
  · intro ρ i h
    exact (key (∑ k, ρ k) ρ i rfl).1 h
  · intro ρ i h
    exact (key (∑ k, ρ k) ρ i rfl).2.1 h
  · intro ρ i h
    exact (key (∑ k, ρ k) ρ i rfl).2.2 h

  /- @proof-region region.target-node.session.dee25366a710e738 end -/

end
end Statlib.Imported

