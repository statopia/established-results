import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_103826e30030eda123b2
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_f9016d0889b0c03e9436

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
theorem squared_mixture_integral_exponential_bound_8698d682 : ∀ (m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) (μ : ℝ)
    (hμ : μ ^ 2 * (k : ℝ) ≤ 1),
    ∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m) ≤
      Real.exp (((k : ℝ) ^ 4 * μ ^ 2) / (m : ℝ) ^ 2) := by
  /- @proof-region region.target-node.session.f9d683a2b976650f begin -/
  intro m k hk2 hkm μ hμ
  have hkernel := clique_likelihood_kernel_146f2b35 m k hkm μ
  classical
  have hBcard : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
    have himg : Finset.univ.image (fun i : Fin k => Fin.castLE hkm i) =
        Finset.univ.filter (fun i : Fin m => i.val < k) := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨i, -, rfl⟩
        simp [Fin.castLE, i.isLt]
      · intro hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_image]
        refine ⟨⟨x.val, hx⟩, Finset.mem_univ _, ?_⟩
        ext
        simp [Fin.castLE]
    rw [← himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Fin.ext
      simpa [Fin.castLE] using congrArg Fin.val hab
  let V : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun π => Finset.univ.filter (fun i => (π i).val < k)
  have hVcard (π : Equiv.Perm (Fin m)) : (V π).card = k := by
    have himg : (V π).image π = Finset.univ.filter (fun i : Fin m => i.val < k) := by
      ext x
      simp only [Finset.mem_image, V, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        refine ⟨π.symm x, ?_, by simp⟩
        simpa using hx
    rw [← Finset.card_image_of_injective (V π) π.injective, himg, hBcard]
  let P : Finset (Finset (Fin m)) := Finset.powersetCard k Finset.univ
  have hVmem (π : Equiv.Perm (Fin m)) : V π ∈ P := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hVcard π⟩
  have hedgeCount (A : Finset (Fin m)) :
      ({e : Edge m | e.val.1 ∈ A ∧ e.val.2 ∈ A} : Set (Edge m)).ncard =
        Nat.choose A.card 2 := by
    let S : Finset (Edge m) :=
      Finset.univ.filter (fun e : Edge m => e.val.1 ∈ A ∧ e.val.2 ∈ A)
    have hset : (↑S : Set (Edge m)) = {e : Edge m | e.val.1 ∈ A ∧ e.val.2 ∈ A} := by
      ext e
      simp [S]
    rw [← hset, Set.ncard_coe_finset, ← Finset.card_powersetCard 2 A]
    refine Finset.card_bij
      (fun e _ => ({e.val.1, e.val.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact he.1
        · rw [hx]; exact he.2
      · have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        simp [Finset.card_pair, hne]
    · intro e1 he1 e2 he2 hpair
      change ({e1.val.1, e1.val.2} : Finset (Fin m)) =
        ({e2.val.1, e2.val.2} : Finset (Fin m)) at hpair
      have h1mem : e1.val.1 ∈ ({e2.val.1, e2.val.2} : Finset (Fin m)) := by
        rw [← hpair]
        simp
      have h2mem : e1.val.2 ∈ ({e2.val.1, e2.val.2} : Finset (Fin m)) := by
        rw [← hpair]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
      rcases h1mem with h11 | h12
      · rcases h2mem with h21 | h22
        · exfalso
          have hv1 : (e1.val.1 : ℕ) < (e1.val.2 : ℕ) := e1.property
          have hveq : (e1.val.1 : ℕ) = (e1.val.2 : ℕ) := by
            calc
              (e1.val.1 : ℕ) = (e2.val.1 : ℕ) := congrArg Fin.val h11
              _ = (e1.val.2 : ℕ) := by rw [← congrArg Fin.val h21]
          omega
        · apply Subtype.ext
          exact Prod.ext h11 h22
      · rcases h2mem with h21 | h22
        · exfalso
          have hv1 : (e1.val.1 : ℕ) < (e1.val.2 : ℕ) := e1.property
          have hv2 : (e2.val.1 : ℕ) < (e2.val.2 : ℕ) := e2.property
          have hveq1 : (e1.val.1 : ℕ) = (e2.val.2 : ℕ) := congrArg Fin.val h12
          have hveq2 : (e1.val.2 : ℕ) = (e2.val.1 : ℕ) := congrArg Fin.val h21
          omega
        · exfalso
          have hv1 : (e1.val.1 : ℕ) < (e1.val.2 : ℕ) := e1.property
          have hveq : (e1.val.1 : ℕ) = (e1.val.2 : ℕ) := by
            calc
              (e1.val.1 : ℕ) = (e2.val.2 : ℕ) := congrArg Fin.val h12
              _ = (e1.val.2 : ℕ) := by rw [← congrArg Fin.val h22]
          omega
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTA, hTcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
      have haA : a ∈ A := hTA (by simp)
      have hbA : b ∈ A := hTA (by simp)
      rcases lt_or_gt_of_ne hab with hablt | hbalt
      · refine ⟨⟨(a, b), hablt⟩, ?_, rfl⟩
        simp [S, haA, hbA]
      · refine ⟨⟨(b, a), hbalt⟩, ?_, ?_⟩
        · simp [S, haA, hbA]
        · simp [Finset.pair_comm]
  have hcliqueInter (π π' : Equiv.Perm (Fin m)) :
      (cliqueEdges m k π ∩ cliqueEdges m k π').ncard =
        Nat.choose ((V π ∩ V π').card) 2 := by
    let A : Finset (Fin m) := V π ∩ V π'
    have hset : cliqueEdges m k π ∩ cliqueEdges m k π' =
        {e : Edge m | e.val.1 ∈ A ∧ e.val.2 ∈ A} := by
      ext e
      simp [cliqueEdges, cliqueVertices, V, A, Finset.mem_inter]
      tauto
    rw [hset, hedgeCount A]
  have hcard_compl (U : Finset (Fin m)) (hU : U.card = k) :
      Fintype.card {x : Fin m // x ∉ U} = m - k := by
    have hcardSum : Fintype.card (U ⊕ {x : Fin m // x ∉ U}) = Fintype.card (Fin m) :=
      Fintype.card_congr (Equiv.sumCompl (fun x : Fin m => x ∈ U))
    rw [Fintype.card_sum] at hcardSum
    have hUf : Fintype.card U = k := by simpa using hU
    simp only [Fintype.card_fin] at hcardSum
    omega
  have exists_perm_maps : ∀ U ∈ P, ∀ W ∈ P,
      ∃ τ : Equiv.Perm (Fin m), W.image τ = U := by
    intro U hU W hW
    rw [Finset.mem_powersetCard] at hU hW
    rcases hU with ⟨-, hUcard⟩
    rcases hW with ⟨-, hWcard⟩
    let e1 : W ≃ U := by
      refine Fintype.equivOfCardEq ?_
      simp [hUcard, hWcard]
    let e2 : {x : Fin m // x ∉ W} ≃ {x : Fin m // x ∉ U} := by
      refine Fintype.equivOfCardEq ?_
      rw [hcard_compl W hWcard, hcard_compl U hUcard]
    let τ : Equiv.Perm (Fin m) :=
      ((Equiv.sumCompl (fun x : Fin m => x ∈ W)).symm.trans
          (Equiv.sumCongr e1 e2)).trans
        (Equiv.sumCompl (fun x : Fin m => x ∈ U))
    have hτmem : ∀ x : Fin m, x ∈ W ↔ τ x ∈ U := by
      intro x
      by_cases hx : x ∈ W
      · have hτx : τ x = (e1 ⟨x, hx⟩).val := by
          simp [τ, Equiv.sumCongr, Equiv.sumCompl_symm_apply_of_pos,
            Equiv.sumCompl_apply_inl, hx]
        constructor
        · intro _
          rw [hτx]
          exact (e1 ⟨x, hx⟩).property
        · intro _
          exact hx
      · have hτx : τ x = (e2 ⟨x, hx⟩).val := by
          simp [τ, Equiv.sumCongr, Equiv.sumCompl_symm_apply_of_neg,
            Equiv.sumCompl_apply_inr, hx]
        constructor
        · intro h
          exact absurd h hx
        · intro hin
          rw [hτx] at hin
          exact False.elim ((e2 ⟨x, hx⟩).property hin)
    refine ⟨τ, ?_⟩
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (hτmem x).mp hx
    · intro hy
      rw [Finset.mem_image]
      refine ⟨τ.symm y, ?_, by simp⟩
      exact (hτmem (τ.symm y)).mpr (by simpa using hy)
  let Fiber : Finset (Fin m) → Finset (Equiv.Perm (Fin m)) :=
    fun U => Finset.univ.filter (fun π => V π = U)
  have hFibEq : ∀ U ∈ P, ∀ W ∈ P, (Fiber U).card = (Fiber W).card := by
    intro U hU W hW
    obtain ⟨τ, hτ⟩ := exists_perm_maps U hU W hW
    have hpre : ∀ i : Fin m, τ i ∈ U ↔ i ∈ W := by
      intro i
      constructor
      · intro hi
        have himg : τ i ∈ W.image τ := by rwa [hτ]
        rw [Finset.mem_image] at himg
        rcases himg with ⟨x, hx, hxe⟩
        have hxi : x = i := τ.injective hxe
        simpa [hxi] using hx
      · intro hi
        rw [← hτ]
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hVcomp : ∀ π : Equiv.Perm (Fin m), V π = U → V (τ.trans π) = W := by
      intro π hπ
      ext i
      have hmem : τ i ∈ V π ↔ (π (τ i)).val < k := by simp [V]
      rw [hπ] at hmem
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      exact hmem.symm.trans (hpre i)
    refine Finset.card_bij (fun π _ => τ.trans π) ?_ ?_ ?_
    · intro π hπ
      have hVπ : V π = U := by simpa [Fiber] using hπ
      simpa [Fiber] using hVcomp π hVπ
    · intro π₁ _ π₂ _ heq
      apply Equiv.ext
      intro i
      have h := congrArg (fun e : Equiv.Perm (Fin m) => e (τ.symm i)) heq
      simpa [Equiv.trans_apply] using h
    · intro ρ hρ
      have hVρ : V ρ = W := by simpa [Fiber] using hρ
      let π : Equiv.Perm (Fin m) := τ.symm.trans ρ
      have hVπ : V π = U := by
        ext i
        have hmem : τ.symm i ∈ V ρ ↔ (ρ (τ.symm i)).val < k := by simp [V]
        rw [hVρ] at hmem
        have hpre' : τ.symm i ∈ W ↔ i ∈ U := by
          have := hpre (τ.symm i)
          simpa using this.symm
        simp only [π, V, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        exact hmem.symm.trans hpre'
      refine ⟨π, ?_, ?_⟩
      · simpa [Fiber] using hVπ
      · ext i
        simp [π, Equiv.trans_apply]
  let B : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < k)
  have hBcard' : B.card = k := hBcard
  have hBmem : B ∈ P := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hBcard'⟩
  let cN : ℕ := (Fiber B).card
  have hFibEq_c : ∀ U ∈ P, (Fiber U).card = cN := by
    intro U hU
    exact hFibEq U hU B hBmem
  have hsum_perm (G : Finset (Fin m) → ℝ) :
      (∑ π : Equiv.Perm (Fin m), G (V π)) = (cN : ℝ) * ∑ U ∈ P, G U := by
    have hfib := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (g := fun π => V π) (f := fun π => G (V π))
    rw [← hfib]
    have hinner : ∀ U : Finset (Fin m),
        (∑ π ∈ Finset.univ.filter (fun π => V π = U), G (V π)) =
          ((Fiber U).card : ℝ) * G U := by
      intro U
      calc
        (∑ π ∈ Finset.univ.filter (fun π => V π = U), G (V π))
            = ∑ π ∈ Finset.univ.filter (fun π => V π = U), G U := by
                refine Finset.sum_congr rfl ?_
                intro π hπ
                have hVU : V π = U := by simpa using hπ
                rw [hVU]
        _ = ((Fiber U).card : ℝ) * G U := by
                simp [Fiber, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hinner]
    have hzero : ∀ U ∈ (Finset.univ : Finset (Finset (Fin m))), U ∉ P →
        ((Fiber U).card : ℝ) * G U = 0 := by
      intro U _ hUP
      have hempty : Fiber U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have hVU : V π = U := by simpa [Fiber] using hπ
        exact hUP (hVU ▸ hVmem π)
      simp [hempty]
    rw [← Finset.sum_subset (Finset.subset_univ P) hzero]
    calc
      (∑ U ∈ P, ((Fiber U).card : ℝ) * G U)
          = ∑ U ∈ P, (cN : ℝ) * G U := by
              refine Finset.sum_congr rfl ?_
              intro U hU
              rw [hFibEq_c U hU]
      _ = (cN : ℝ) * ∑ U ∈ P, G U := by
              rw [Finset.mul_sum]
  have hcN_pos : 0 < cN := by
    have hid : (1 : Equiv.Perm (Fin m)) ∈ Fiber B := by
      simp [Fiber, V, B]
    exact Finset.card_pos.mpr ⟨1, hid⟩
  have hpanj : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (cN : ℝ) * (P.card : ℝ) := by
    have h := hsum_perm (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hdouble_perm :
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        Real.exp (μ ^ 2 * ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ))) =
        (cN : ℝ) ^ 2 *
          ∑ U ∈ P, ∑ W ∈ P,
            Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ)) := by
    have hstep1 :
        (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (μ ^ 2 * ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ))) =
        ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (μ ^ 2 * (Nat.choose ((V π ∩ V π').card) 2 : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro π _
      refine Finset.sum_congr rfl ?_
      intro π' _
      rw [hcliqueInter π π']
    rw [hstep1]
    have hinner : ∀ π : Equiv.Perm (Fin m),
        (∑ π' : Equiv.Perm (Fin m),
          Real.exp (μ ^ 2 * (Nat.choose ((V π ∩ V π').card) 2 : ℝ))) =
          (cN : ℝ) * ∑ W ∈ P,
            Real.exp (μ ^ 2 * (Nat.choose ((V π ∩ W).card) 2 : ℝ)) := by
      intro π
      exact hsum_perm (fun U =>
        Real.exp (μ ^ 2 * (Nat.choose ((V π ∩ U).card) 2 : ℝ)))
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have houter : (∑ π : Equiv.Perm (Fin m),
        ∑ W ∈ P, Real.exp (μ ^ 2 * (Nat.choose ((V π ∩ W).card) 2 : ℝ))) =
        (cN : ℝ) * ∑ U ∈ P, ∑ W ∈ P,
          Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ)) := by
      exact hsum_perm (fun U => ∑ W ∈ P,
        Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ)))
    rw [houter]
    ring
  have hsquare := hkernel.2.2.2.2.2.2
  have hPcard_pos : 0 < P.card := by
    change 0 < (Finset.powersetCard k Finset.univ).card
    rw [Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkm
  have hintegral_subset :
      (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
        ((P.card : ℝ) ^ 2)⁻¹ *
          ∑ U ∈ P, ∑ W ∈ P,
            Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ)) := by
    rw [hsquare, hdouble_perm, hpanj]
    let S : ℝ := ∑ U ∈ P, ∑ W ∈ P,
      Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))
    have hc : (cN : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcN_pos)
    have hp : (P.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hPcard_pos)
    change ((((cN : ℝ) * (P.card : ℝ)) ^ 2)⁻¹ * ((cN : ℝ) ^ 2 * S)) =
      ((P.card : ℝ) ^ 2)⁻¹ * S
    field_simp [hc, hp]
  let J : Finset ℕ := Finset.Icc (max 0 (k - (m - k))) k
  have hCcard : ∀ U ∈ P, (Finset.univ \ U).card = m - k := by
    intro U hU
    have hUk : U.card = k := (Finset.mem_powersetCard.mp hU).2
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) U
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hinter_mem_J : ∀ U ∈ P, ∀ W ∈ P, (U ∩ W).card ∈ J := by
    intro U hU W hW
    have hUk : U.card = k := (Finset.mem_powersetCard.mp hU).2
    have hWk : W.card = k := (Finset.mem_powersetCard.mp hW).2
    have hdiff_le : (W \ U).card ≤ (Finset.univ \ U).card := by
      refine Finset.card_le_card ?_
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    have hC := hCcard U hU
    have hsplit := Finset.card_sdiff_add_card_inter W U
    have hinter_comm : (W ∩ U).card = (U ∩ W).card := by
      rw [Finset.inter_comm]
    have hupper : (U ∩ W).card ≤ k := by
      calc
        (U ∩ W).card ≤ U.card := Finset.card_le_card (Finset.inter_subset_left)
        _ = k := hUk
    have hmain : k ≤ (m - k) + (U ∩ W).card := by
      calc
        k = W.card := hWk.symm
        _ = (W \ U).card + (W ∩ U).card := hsplit.symm
        _ = (W \ U).card + (U ∩ W).card := by rw [hinter_comm]
        _ ≤ (Finset.univ \ U).card + (U ∩ W).card :=
              Nat.add_le_add_right hdiff_le _
        _ = (m - k) + (U ∩ W).card := by rw [hC]
    have hlower : max 0 (k - (m - k)) ≤ (U ∩ W).card := by
      omega
    change (U ∩ W).card ∈ Finset.Icc (max 0 (k - (m - k))) k
    exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩
  have hcount_inter : ∀ U ∈ P, ∀ j ∈ J,
      (P.filter (fun W => (U ∩ W).card = j)).card =
        Nat.choose k j * Nat.choose (m - k) (k - j) := by
    intro U hU j hj
    have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
    let C : Finset (Fin m) := Finset.univ \ U
    have hC : C.card = m - k := hCcard U hU
    change j ∈ Finset.Icc (max 0 (k - (m - k))) k at hj
    have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
    let D : Finset (Finset (Fin m) × Finset (Fin m)) :=
      U.powersetCard j ×ˢ C.powersetCard (k - j)
    have hDcard : D.card = Nat.choose k j * Nat.choose (m - k) (k - j) := by
      dsimp [D]
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hUcard, hC]
    rw [← hDcard]
    symm
    refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨A, B⟩
      simp only [D, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hAU, hAcard⟩, ⟨hBC, hBcard⟩⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        have hxU : x ∈ U := hAU hxA
        have hxnot : x ∉ U := (Finset.mem_sdiff.mp (hBC hxB)).2
        exact hxnot hxU
      have hUnionCard : (A ∪ B).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
        omega
      have hInP : A ∪ B ∈ P := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hUnionCard⟩
      have hInter : U ∩ (A ∪ B) = A := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxU, hxAB⟩
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact hxA
          · exfalso
            exact (Finset.mem_sdiff.mp (hBC hxB)).2 hxU
        · intro hxA
          exact Finset.mem_inter.mpr
            ⟨hAU hxA, Finset.mem_union.mpr (Or.inl hxA)⟩
      simp only [Finset.mem_filter]
      exact ⟨hInP, by rw [hInter, hAcard]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨A, B⟩
      rcases p₂ with ⟨A', B'⟩
      simp only [D, Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨⟨hAU, _⟩, ⟨hBC, _⟩⟩
      rcases hp₂ with ⟨⟨hA'U, _⟩, ⟨hB'C, _⟩⟩
      simp only at heq
      have hAeq : A = A' := by
        ext x
        constructor
        · intro hxA
          have hxU : x ∈ U := hAU hxA
          have hxUnion : x ∈ A' ∪ B' := by
            rw [← heq]
            exact Finset.mem_union.mpr (Or.inl hxA)
          rcases Finset.mem_union.mp hxUnion with hxA' | hxB'
          · exact hxA'
          · exfalso
            exact (Finset.mem_sdiff.mp (hB'C hxB')).2 hxU
        · intro hxA'
          have hxU : x ∈ U := hA'U hxA'
          have hxUnion : x ∈ A ∪ B := by
            rw [heq]
            exact Finset.mem_union.mpr (Or.inl hxA')
          rcases Finset.mem_union.mp hxUnion with hxA | hxB
          · exact hxA
          · exfalso
            exact (Finset.mem_sdiff.mp (hBC hxB)).2 hxU
      have hBeq : B = B' := by
        ext x
        constructor
        · intro hxB
          have hxnotU : x ∉ U := (Finset.mem_sdiff.mp (hBC hxB)).2
          have hxUnion : x ∈ A' ∪ B' := by
            rw [← heq]
            exact Finset.mem_union.mpr (Or.inr hxB)
          rcases Finset.mem_union.mp hxUnion with hxA' | hxB'
          · exact False.elim (hxnotU (hA'U hxA'))
          · exact hxB'
        · intro hxB'
          have hxnotU : x ∉ U := (Finset.mem_sdiff.mp (hB'C hxB')).2
          have hxUnion : x ∈ A ∪ B := by
            rw [heq]
            exact Finset.mem_union.mpr (Or.inr hxB')
          rcases Finset.mem_union.mp hxUnion with hxA | hxB
          · exact False.elim (hxnotU (hAU hxA))
          · exact hxB
      exact Prod.ext hAeq hBeq
    · intro W hW
      simp only [Finset.mem_filter] at hW
      rcases hW with ⟨hWP, hWj⟩
      have hWk : W.card = k := (Finset.mem_powersetCard.mp hWP).2
      let A : Finset (Fin m) := U ∩ W
      let B : Finset (Fin m) := W \ U
      have hA : A ∈ U.powersetCard j := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.inter_subset_left, ?_⟩
        exact hWj
      have hBcard : B.card = k - j := by
        have hsplit := Finset.card_sdiff_add_card_inter W U
        have hcomm : (W ∩ U).card = j := by
          rw [Finset.inter_comm]
          exact hWj
        dsimp [B]
        omega
      have hB : B ∈ C.powersetCard (k - j) := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hBcard⟩
        intro x hx
        simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and] at ⊢
        exact (Finset.mem_sdiff.mp hx).2
      have hpair : (A, B) ∈ D := by
        simp only [D, Finset.mem_product]
        exact ⟨hA, hB⟩
      refine ⟨(A, B), hpair, ?_⟩
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  have hfixed_sum : ∀ U ∈ P,
      (∑ W ∈ P, Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))) =
        ∑ j ∈ J,
          ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
            Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
    intro U hU
    have hkJ : k ∈ J := by
      change k ∈ Finset.Icc (max 0 (k - (m - k))) k
      rw [Finset.mem_Icc]
      constructor <;> omega
    let defaultJ : ↥J := ⟨k, hkJ⟩
    let g : Finset (Fin m) → ↥J := fun W =>
      if hW : W ∈ P then
        (⟨(U ∩ W).card, hinter_mem_J U hU W hW⟩ : ↥J)
      else defaultJ
    have hfib := Finset.sum_fiberwise (s := P) (g := g)
      (f := fun W => Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ)))
    rw [← hfib]
    rw [← Finset.sum_attach J (fun j =>
      ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
        Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)))]
    refine Finset.sum_congr rfl ?_
    intro idx _
    have hfilter : P.filter (fun W => g W = idx) =
        P.filter (fun W => (U ∩ W).card = idx.val) := by
      apply Finset.filter_congr
      intro W hW
      dsimp [g]
      rw [dif_pos hW]
      constructor
      · intro h
        exact congrArg Subtype.val h
      · intro h
        apply Subtype.ext
        exact h
    rw [hfilter]
    calc
      (∑ W ∈ P.filter (fun W => (U ∩ W).card = idx.val),
          Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))) =
          ∑ W ∈ P.filter (fun W => (U ∩ W).card = idx.val),
            Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro W hW
          have hcard : (U ∩ W).card = idx.val := (Finset.mem_filter.mp hW).2
          rw [hcard]
      _ = ((P.filter (fun W => (U ∩ W).card = idx.val)).card : ℝ) *
            Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.choose k idx.val * Nat.choose (m - k) (k - idx.val) : ℕ) : ℝ) *
            Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
          rw [hcount_inter U hU idx.val idx.property]
  have hpair_sum :
      (∑ U ∈ P, ∑ W ∈ P,
        Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))) =
        (P.card : ℝ) *
          ∑ j ∈ J,
            ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
    calc
      (∑ U ∈ P, ∑ W ∈ P,
        Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))) =
          ∑ U ∈ P, ∑ j ∈ J,
            ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro U hU
            exact hfixed_sum U hU
      _ = (P.card : ℝ) *
          ∑ j ∈ J,
            ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hPcard_eq_choose : P.card = Nat.choose m k := by
    change (Finset.powersetCard k Finset.univ).card = Nat.choose m k
    rw [Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
  have hintegral_hypergeom :
      (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
        ∑ j ∈ J,
          (((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
              (Nat.choose m k : ℝ)) *
            Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ))) := by
    let U_sum : ℝ := ∑ j ∈ J,
      ((Nat.choose k j * Nat.choose (m - k) (k - j) : ℕ) : ℝ) *
        Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ))
    have hp : (P.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hPcard_pos)
    have hch : (Nat.choose m k : ℝ) ≠ 0 := by rw [← hPcard_eq_choose]; exact hp
    calc
      (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
          ((P.card : ℝ) ^ 2)⁻¹ *
            (∑ U ∈ P, ∑ W ∈ P,
              Real.exp (μ ^ 2 * (Nat.choose ((U ∩ W).card) 2 : ℝ))) :=
            hintegral_subset
      _ = ((P.card : ℝ) ^ 2)⁻¹ * ((P.card : ℝ) * U_sum) := by
            rw [hpair_sum]
      _ = (P.card : ℝ)⁻¹ * U_sum := by
            field_simp [hp]
      _ = ∑ j ∈ J,
          (((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
              (Nat.choose m k : ℝ)) *
            Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j hj
            dsimp [U_sum]
            rw [hPcard_eq_choose]
            push_cast
            field_simp [hch]
  let φR : ℝ → ℝ := fun x => Real.exp (μ ^ 2 * (x * (x - 1) / 2))
  have hφconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      φR ((1 - t) * x + t * y) ≤ (1 - t) * φR x + t * φR y := by
    intro x y t ht0 ht1
    let z : ℝ := (1 - t) * x + t * y
    let g : ℝ → ℝ := fun u => μ ^ 2 * (u * (u - 1) / 2)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmu2 : 0 ≤ μ ^ 2 := sq_nonneg μ
    have hdiff : (1 - t) * g x + t * g y - g z =
        μ ^ 2 * (t * (1 - t) * (y - x) ^ 2 / 2) := by
      dsimp [g, z]
      ring
    have hnonneg : 0 ≤ (1 - t) * g x + t * g y - g z := by
      rw [hdiff]
      have hsq : 0 ≤ (y - x) ^ 2 := sq_nonneg _
      positivity
    have hgconv : g z ≤ (1 - t) * g x + t * g y := by linarith
    have hzle : Real.exp (g z) ≤ Real.exp ((1 - t) * g x + t * g y) :=
      Real.exp_le_exp.mpr hgconv
    have hexp0 : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    unfold ConvexOn at hexp0
    have hexp := hexp0.2 (Set.mem_univ (g x)) (Set.mem_univ (g y))
      h1t ht0 (by ring)
    have hexp' : Real.exp ((1 - t) * g x + t * g y) ≤
        (1 - t) * Real.exp (g x) + t * Real.exp (g y) := by
      simpa [smul_eq_mul] using hexp
    calc
      φR ((1 - t) * x + t * y) = Real.exp (g z) := rfl
      _ ≤ Real.exp ((1 - t) * g x + t * g y) := hzle
      _ ≤ (1 - t) * Real.exp (g x) + t * Real.exp (g y) := hexp'
      _ = (1 - t) * φR x + t * φR y := rfl
  have hφR_nat (j : ℕ) :
      φR (j : ℝ) = Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
    simp [φR, Nat.cast_choose_two]
  have hmpos : 1 ≤ m := by omega
  have hconvord_raw := ext_convex_ordering_of_the_hypergeometric_f9016d08
    m k k hmpos hkm hkm φR hφconv
  have hconvord :
      (∑ j ∈ J,
        (((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
            (Nat.choose m k : ℝ)) *
          Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)))) ≤
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
    simpa [J, hφR_nat] using hconvord_raw
  let pR : ℝ := (k : ℝ) / (m : ℝ)
  have hmreal_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpR_nonneg : 0 ≤ pR := by
    dsimp [pR]
    positivity
  have hpR_le_one : pR ≤ 1 := by
    dsimp [pR]
    rw [div_le_one hmreal_pos]
    exact_mod_cast hkm
  have h1mp_nonneg : 0 ≤ 1 - pR := sub_nonneg.mpr hpR_le_one
  let μB : Measure Bool :=
    ENNReal.ofReal pR • Measure.dirac true +
      ENNReal.ofReal (1 - pR) • Measure.dirac false
  have hμB_true : μB {true} = ENNReal.ofReal pR := by
    simp [μB]
  have hμB_false : μB {false} = ENNReal.ofReal (1 - pR) := by
    simp [μB]
  have hμB_real_true : μB.real {true} = pR := by
    rw [MeasureTheory.Measure.real, hμB_true, ENNReal.toReal_ofReal hpR_nonneg]
  have hμB_real_false : μB.real {false} = 1 - pR := by
    rw [MeasureTheory.Measure.real, hμB_false, ENNReal.toReal_ofReal h1mp_nonneg]
  haveI : IsFiniteMeasure μB := by
    constructor
    dsimp [μB]
    simp [Measure.add_apply, Measure.smul_apply]
  have hweight_singleton : ∀ ω : Fin k → Bool,
      (Measure.pi (fun _ : Fin k => μB)).real {ω} =
        ∏ i : Fin k, if ω i then pR else 1 - pR := by
    intro ω
    rw [MeasureTheory.Measure.real, Measure.pi_singleton]
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    cases h : ω i
    · simp only [Bool.false_eq_true, if_false]
      rw [hμB_false, ENNReal.toReal_ofReal h1mp_nonneg]
    · simp only [if_true]
      rw [hμB_true, ENNReal.toReal_ofReal hpR_nonneg]
  have hint_formula (F : (Fin k → Bool) → ℝ) :
      (∫ ω : Fin k → Bool, F ω ∂(Measure.pi (fun _ : Fin k => μB))) =
        ∑ ω : Fin k → Bool,
          (∏ i : Fin k, if ω i then pR else 1 - pR) * F ω := by
    haveI : IsFiniteMeasure (Measure.pi (fun _ : Fin k => μB)) := inferInstance
    have hint : Integrable F (Measure.pi (fun _ : Fin k => μB)) := Integrable.of_finite
    rw [integral_fintype F hint]
    refine Finset.sum_congr rfl ?_
    intro ω _
    rw [hweight_singleton ω, smul_eq_mul]
  let supportTrue : (Fin k → Bool) → Finset (Fin k) :=
    fun ω => Finset.univ.filter (fun i => ω i = true)
  have hweight_prod : ∀ ω : Fin k → Bool,
      (∏ i : Fin k, if ω i then pR else 1 - pR) =
        pR ^ (supportTrue ω).card * (1 - pR) ^ (k - (supportTrue ω).card) := by
    intro ω
    rw [Finset.prod_ite]
    have hnot : Finset.univ.filter (fun i : Fin k => ¬ ω i = true) =
        Finset.univ \ supportTrue ω := by
      ext i
      simp [supportTrue]
    rw [hnot]
    have hsubcard : (Finset.univ \ supportTrue ω).card =
        k - (supportTrue ω).card := by
      have h := Finset.card_sdiff_add_card_inter
        (Finset.univ : Finset (Fin k)) (supportTrue ω)
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [Finset.prod_const, Finset.prod_const, hsubcard]
  have hbinom_integral :
      (∫ ω : Fin k → Bool,
          Real.exp (μ ^ 2 * (Nat.choose (supportTrue ω).card 2 : ℝ))
          ∂(Measure.pi (fun _ : Fin k => μB))) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * pR ^ j * (1 - pR) ^ (k - j) *
            Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by
    rw [hint_formula]
    have htoSubsets :
        (∑ ω : Fin k → Bool,
          (∏ i : Fin k, if ω i then pR else 1 - pR) *
            Real.exp (μ ^ 2 * (Nat.choose (supportTrue ω).card 2 : ℝ))) =
        ∑ S : Finset (Fin k),
          pR ^ S.card * (1 - pR) ^ (k - S.card) *
            Real.exp (μ ^ 2 * (Nat.choose S.card 2 : ℝ)) := by
      refine Finset.sum_bij (fun ω _ => supportTrue ω) ?_ ?_ ?_ ?_
      · intro ω _
        exact Finset.mem_univ _
      · intro ω₁ _ ω₂ _ hω
        change supportTrue ω₁ = supportTrue ω₂ at hω
        funext i
        have hmem : i ∈ supportTrue ω₁ ↔ i ∈ supportTrue ω₂ := by rw [hω]
        simp [supportTrue] at hmem
        cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
      · intro S _
        let ω : Fin k → Bool := fun i => decide (i ∈ S)
        refine ⟨ω, Finset.mem_univ _, ?_⟩
        ext i
        simp [supportTrue, ω]
      · intro ω _
        rw [hweight_prod ω]
    rw [htoSubsets]
    let g : Finset (Fin k) → Fin (k + 1) := fun S =>
      ⟨S.card, Nat.lt_succ_of_le (by
        have hle := Finset.card_le_card (Finset.subset_univ S)
        simpa using hle)⟩
    have hfib := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Finset (Fin k)))) (g := g)
      (f := fun S => pR ^ S.card * (1 - pR) ^ (k - S.card) *
        Real.exp (μ ^ 2 * (Nat.choose S.card 2 : ℝ)))
    rw [← hfib]
    have hinner : ∀ idx : Fin (k + 1),
        (∑ S ∈ Finset.univ.filter (fun S => g S = idx),
          pR ^ S.card * (1 - pR) ^ (k - S.card) *
            Real.exp (μ ^ 2 * (Nat.choose S.card 2 : ℝ))) =
        (Nat.choose k idx.val : ℝ) * pR ^ idx.val *
          (1 - pR) ^ (k - idx.val) *
            Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
      intro idx
      have hfilter : Finset.univ.filter (fun S : Finset (Fin k) => g S = idx) =
          Finset.powersetCard idx.val Finset.univ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard]
        constructor
        · intro hg
          have hcard : S.card = idx.val := congrArg Fin.val hg
          exact ⟨Finset.subset_univ _, hcard⟩
        · intro hS
          apply Fin.ext
          exact hS.2
      rw [hfilter]
      calc
        (∑ S ∈ Finset.powersetCard idx.val Finset.univ,
          pR ^ S.card * (1 - pR) ^ (k - S.card) *
            Real.exp (μ ^ 2 * (Nat.choose S.card 2 : ℝ))) =
            ∑ S ∈ Finset.powersetCard idx.val Finset.univ,
              pR ^ idx.val * (1 - pR) ^ (k - idx.val) *
                Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro S hS
              have hcard : S.card = idx.val := (Finset.mem_powersetCard.mp hS).2
              rw [hcard]
        _ = ((Finset.powersetCard idx.val Finset.univ).card : ℝ) *
              (pR ^ idx.val * (1 - pR) ^ (k - idx.val) *
                Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose k idx.val : ℝ) * pR ^ idx.val *
              (1 - pR) ^ (k - idx.val) *
                Real.exp (μ ^ 2 * (Nat.choose idx.val 2 : ℝ)) := by
              rw [Finset.card_powersetCard]
              have hcarduniv : (Finset.univ : Finset (Fin k)).card = k := by simp
              rw [hcarduniv]
              ring
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (Nat.choose k j : ℝ) * pR ^ j * (1 - pR) ^ (k - j) *
        Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ))) (k + 1)
  let X : Fin k → (Fin k → Bool) → ℝ :=
    fun i ω => if ω i then 1 else 0
  have hprod_X : ∀ (S : Finset (Fin k)) (ω : Fin k → Bool),
      (∏ i ∈ S, X i ω) = if S ⊆ supportTrue ω then 1 else 0 := by
    intro S ω
    by_cases hS : S ⊆ supportTrue ω
    · rw [if_pos hS]
      refine Finset.prod_eq_one ?_
      intro x hx
      have hxsup : x ∈ supportTrue ω := hS hx
      simp [supportTrue] at hxsup
      simp [X, hxsup]
    · rw [if_neg hS]
      have hx : ∃ x ∈ S, x ∉ supportTrue ω := by
        by_contra h
        push_neg at h
        exact hS h
      rcases hx with ⟨x, hxS, hxnot⟩
      have hx0 : X x ω = 0 := by
        have hne : ω x ≠ true := by simpa [supportTrue] using hxnot
        cases hv : ω x
        · simp [X, hv]
        · exact False.elim (hne hv)
      exact Finset.prod_eq_zero hxS hx0
  let J2 : Finset (Finset (Fin k)) := Finset.powersetCard 2 Finset.univ
  have hsum_choose : ∀ ω : Fin k → Bool,
      (∑ S : ↥J2, (∏ i ∈ S.val, X i ω)) =
        (Nat.choose (supportTrue ω).card 2 : ℝ) := by
    intro ω
    rw [Finset.sum_coe_sort J2 (fun S => ∏ i ∈ S, X i ω)]
    simp_rw [hprod_X _ ω]
    have hfilter : J2.filter (fun S => S ⊆ supportTrue ω) =
        Finset.powersetCard 2 (supportTrue ω) := by
      ext S
      simp only [J2, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · intro h
        exact ⟨h.2, h.1⟩
      · intro h
        exact ⟨h.2, h.1⟩
    calc
      (∑ S ∈ J2, if S ⊆ supportTrue ω then (1 : ℝ) else 0) =
          ∑ S ∈ J2.filter (fun S => S ⊆ supportTrue ω), (1 : ℝ) := by
            rw [Finset.sum_filter]
      _ = ((J2.filter (fun S => S ⊆ supportTrue ω)).card : ℝ) := by
            simp
      _ = (Nat.choose (supportTrue ω).card 2 : ℝ) := by
            rw [hfilter, Finset.card_powersetCard]
  have hprod_f : ∀ ω : Fin k → Bool,
      (∏ S : ↥J2, |Real.exp (μ ^ 2 * (∏ i ∈ S.val, X i ω))|) =
        Real.exp (μ ^ 2 * (Nat.choose (supportTrue ω).card 2 : ℝ)) := by
    intro ω
    simp_rw [abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, hsum_choose ω]
  have hμB_univ : μB Set.univ = 1 := by
    have hsum : ENNReal.ofReal pR + ENNReal.ofReal (1 - pR) = 1 := by
      rw [← ENNReal.ofReal_add hpR_nonneg h1mp_nonneg]
      norm_num
    simp [μB, hsum]
  haveI : IsProbabilityMeasure μB := ⟨hμB_univ⟩
  have hμCyl_enn : ∀ S : ↥J2,
      (Measure.pi (fun _ : Fin k => μB))
          {ω : Fin k → Bool | ∀ i ∈ S.val, ω i = true} =
        (ENNReal.ofReal pR) ^ 2 := by
    intro S
    have hSsub : S.val ⊆ Finset.univ := Finset.subset_univ _
    have hScard : S.val.card = 2 := (Finset.mem_powersetCard.mp S.property).2
    let sets : Fin k → Set Bool :=
      fun i => if i ∈ S.val then {true} else Set.univ
    have hseteq : {ω : Fin k → Bool | ∀ i ∈ S.val, ω i = true} =
        Set.univ.pi sets := by
      ext ω
      constructor
      · intro h i _
        by_cases hi : i ∈ S.val
        · simp [sets, hi, h i hi]
        · simp [sets, hi]
      · intro h i hi
        have hmem : ω i ∈ sets i := h i (Set.mem_univ i)
        simpa [sets, hi] using hmem
    rw [hseteq, Measure.pi_pi]
    have hfac : ∀ i : Fin k,
        μB (sets i) = if i ∈ S.val then ENNReal.ofReal pR else 1 := by
      intro i
      by_cases hi : i ∈ S.val
      · have hset : sets i = {true} := by simp [sets, hi]
        rw [hset, hμB_true, if_pos hi]
      · have hset : sets i = Set.univ := by simp [sets, hi]
        rw [hset, hμB_univ, if_neg hi]
    simp_rw [hfac]
    rw [Finset.prod_ite]
    have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ S.val) = S.val := by
      ext i
      simp
    rw [hfilt]
    simp [Finset.prod_const, hScard]
  have hμCyl_real : ∀ S : ↥J2,
      (Measure.pi (fun _ : Fin k => μB)).real
          {ω : Fin k → Bool | ∀ i ∈ S.val, ω i = true} = pR ^ 2 := by
    intro S
    rw [MeasureTheory.Measure.real, hμCyl_enn S, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hpR_nonneg]
  let pfin : ↥J2 → ℝ := fun _ => ((k - 1 : ℕ) : ℝ)
  let f : ↥J2 → (Fin k → Bool) → ℝ :=
    fun S ω => Real.exp (μ ^ 2 * (∏ i ∈ S.val, X i ω))
  have hpair_int (S : ↥J2) :
      (∫ ω : Fin k → Bool, |f S ω| ^ (pfin S)
          ∂(Measure.pi (fun _ : Fin k => μB))) =
        1 + pR ^ 2 * (Real.exp (μ ^ 2 * pfin S) - 1) := by
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin k => μB)) := inferInstance
    have hpoint : ∀ ω : Fin k → Bool,
        |f S ω| ^ (pfin S) =
          1 + (Real.exp (μ ^ 2 * pfin S) - 1) *
            (if ∀ i ∈ S.val, ω i = true then (1 : ℝ) else 0) := by
      intro ω
      have hpos : 0 ≤ f S ω := le_of_lt (Real.exp_pos _)
      rw [abs_of_nonneg hpos]
      dsimp [f]
      rw [← Real.exp_mul]
      by_cases h : ∀ i ∈ S.val, ω i = true
      · have hsub : S.val ⊆ supportTrue ω := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩
        have hprod1 : (∏ i ∈ S.val, X i ω) = 1 := by
          rw [hprod_X S.val ω, if_pos hsub]
        have hif : (if ∀ i ∈ S.val, ω i = true then (1 : ℝ) else 0) = 1 :=
          if_pos h
        rw [hprod1, hif]
        have harg : (μ ^ 2 * 1) * pfin S = μ ^ 2 * pfin S := by ring
        rw [harg]
        ring
      · have hsub : ¬ S.val ⊆ supportTrue ω := by
          intro hs
          apply h
          intro i hi
          exact (Finset.mem_filter.mp (hs hi)).2
        have hprod0 : (∏ i ∈ S.val, X i ω) = 0 := by
          rw [hprod_X S.val ω, if_neg hsub]
        have hif : (if ∀ i ∈ S.val, ω i = true then (1 : ℝ) else 0) = 0 :=
          if_neg h
        rw [hprod0, hif]
        simp
    rw [show (fun ω : Fin k → Bool => |f S ω| ^ (pfin S)) =
      fun ω => 1 + (Real.exp (μ ^ 2 * pfin S) - 1) *
        (if ∀ i ∈ S.val, ω i = true then (1 : ℝ) else 0) from funext hpoint]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have hconst : (∫ _ω : Fin k → Bool, (1 : ℝ)
        ∂(Measure.pi (fun _ : Fin k => μB))) = 1 := by simp
    rw [hconst, integral_const_mul]
    have hmeas : MeasurableSet
        {ω : Fin k → Bool | ∀ i ∈ S.val, ω i = true} :=
      (Set.toFinite _).measurableSet
    have hind_eq : (fun ω : Fin k → Bool =>
        if ∀ i ∈ S.val, ω i = true then (1 : ℝ) else 0) =
        Set.indicator {ω : Fin k → Bool | ∀ i ∈ S.val, ω i = true}
          (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ∀ i ∈ S.val, ω i = true <;> simp [Set.indicator, h]
    rw [hind_eq, integral_indicator_const (1 : ℝ) hmeas, hμCyl_real S]
    simp [smul_eq_mul]
    ring
  have hincident_card : ∀ i : Fin k,
      (J2.filter (fun S => i ∈ S)).card = k - 1 := by
    intro i
    let T1 : Finset (Finset (Fin k)) :=
      (Finset.univ.erase i).powersetCard 1
    have hT1card : T1.card = k - 1 := by
      dsimp [T1]
      rw [Finset.card_powersetCard]
      simp [Finset.card_erase_of_mem, Nat.choose_one_right]
    rw [← hT1card]
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      simp only [J2, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨-, hScard⟩, hiS⟩
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp only [Finset.mem_erase] at hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact hx.1
      · rw [Finset.card_erase_of_mem hiS, hScard]
    · intro S₁ hS₁ S₂ hS₂ herase
      simp only [J2, Finset.mem_filter] at hS₁ hS₂
      change S₁.erase i = S₂.erase i at herase
      have hi1 : i ∈ S₁ := hS₁.2
      have hi2 : i ∈ S₂ := hS₂.2
      calc
        S₁ = insert i (S₁.erase i) := (Finset.insert_erase hi1).symm
        _ = insert i (S₂.erase i) := by rw [herase]
        _ = S₂ := Finset.insert_erase hi2
    · intro U hU
      simp only [T1, Finset.mem_powersetCard] at hU
      rcases hU with ⟨hUsub, hUcard⟩
      have hiU : i ∉ U := by
        intro hi
        have := hUsub hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
        exact this rfl
      refine ⟨insert i U, ?_, ?_⟩
      · simp only [J2, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp⟩
        rw [Finset.card_insert_of_notMem hiU, hUcard]
      · exact Finset.erase_insert hiU
  have hcover : ∀ i : Fin k,
      ∑ S : ↥J2, (if i ∈ S.val then (pfin S)⁻¹ else (0 : ℝ)) = 1 := by
    intro i
    change (∑ S : ↥J2,
      (if i ∈ S.val then (((k - 1 : ℕ) : ℝ)⁻¹) else (0 : ℝ))) = 1
    rw [Finset.sum_coe_sort J2
      (fun S : Finset (Fin k) =>
        if i ∈ S then (((k - 1 : ℕ) : ℝ)⁻¹) else (0 : ℝ))]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, hincident_card i]
    have hq : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show k - 1 ≠ 0 by omega)
    field_simp [hq]
  have hT_nonempty : ∀ S : ↥J2, (S.val).Nonempty := by
    intro S
    have hScard : S.val.card = 2 := (Finset.mem_powersetCard.mp S.property).2
    exact Finset.card_pos.mp (by omega)
  have hpfin_ge_one : ∀ S : ↥J2, 1 ≤ pfin S := by
    intro S
    dsimp [pfin]
    exact_mod_cast (show 1 ≤ k - 1 by omega)
  have hf_meas : ∀ S : ↥J2, Measurable (f S) := by
    intro S
    exact measurable_of_finite (f S)
  have hf_dep : ∀ S : ↥J2, ∀ x z : Fin k → Bool,
      (∀ i ∈ S.val, x i = z i) → f S x = f S z := by
    intro S x z hxz
    dsimp [f]
    congr 1
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp [X, hxz i hi]
  have hf_mem : ∀ S : ↥J2,
      MemLp (fun ω : Fin k → Bool =>
        if h : (S.val).Nonempty then f S ω else 0)
        (ENNReal.ofReal (pfin S)) (Measure.pi (fun _ : Fin k => μB)) := by
    intro S
    refine MemLp.of_bound ?_ (Real.exp (μ ^ 2)) ?_
    · exact (measurable_of_finite _).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro ω
      have hne : (S.val).Nonempty := hT_nonempty S
      simp only [dif_pos hne]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hprod_le_one : (∏ i ∈ S.val, X i ω) ≤ 1 := by
        rw [hprod_X S.val ω]
        split_ifs <;> norm_num
      nlinarith [sq_nonneg μ]
  have hfinner_all :=
    ext_finner_s_inequality_finner_1992_see_lemma_6_103826e3
      (p := pfin) (T := fun S : ↥J2 => S.val)
      hT_nonempty hpfin_ge_one hcover
      (Ω := fun _ : Fin k => Bool)
      (mΩ := fun _ => inferInstance)
      (μ := fun _ : Fin k => μB)
      f hf_meas hf_dep hf_mem
  have hfinner_ineq := hfinner_all.2
  have hprod_f' : ∀ ω : Fin k → Bool,
      (∏ S : ↥J2, |f S ω|) =
        Real.exp (μ ^ 2 * (Nat.choose (supportTrue ω).card 2 : ℝ)) := by
    intro ω
    simpa [f] using hprod_f ω
  simp_rw [hprod_f'] at hfinner_ineq
  rw [hbinom_integral] at hfinner_ineq
  let qR : ℝ := ((k - 1 : ℕ) : ℝ)
  let A : ℝ := 1 + pR ^ 2 * (Real.exp (μ ^ 2 * qR) - 1)
  have hqR_nonneg : 0 ≤ qR := by dsimp [qR]; positivity
  have hexp_q_ge_one : 1 ≤ Real.exp (μ ^ 2 * qR) :=
    Real.one_le_exp (mul_nonneg (sq_nonneg μ) hqR_nonneg)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ pR ^ 2 * (Real.exp (μ ^ 2 * qR) - 1) :=
      mul_nonneg (sq_nonneg pR) (sub_nonneg.mpr hexp_q_ge_one)
    linarith
  have hprod_rhs :
      (∏ S : ↥J2,
        (∫ ω : Fin k → Bool, |f S ω| ^ (pfin S)
          ∂(Measure.pi (fun _ : Fin k => μB))) ^ ((1 : ℝ) / (pfin S))) =
        A ^ ((k : ℝ) / 2) := by
    have hterm : ∀ S : ↥J2,
        (∫ ω : Fin k → Bool, |f S ω| ^ (pfin S)
          ∂(Measure.pi (fun _ : Fin k => μB))) = A := by
      intro S
      simpa [A, qR, pfin] using hpair_int S
    simp_rw [hterm]
    have hpconst : ∀ S : ↥J2, pfin S = qR := fun _ => rfl
    simp_rw [hpconst]
    have hcard : Fintype.card ↥J2 = Nat.choose k 2 := by
      rw [Fintype.card_coe]
      dsimp [J2]
      rw [Finset.card_powersetCard]
      simp
    calc
      (∏ S : ↥J2, A ^ ((1 : ℝ) / qR)) =
          (A ^ ((1 : ℝ) / qR)) ^ (Fintype.card ↥J2) := by
            simp
      _ = (A ^ ((1 : ℝ) / qR)) ^ ((Nat.choose k 2 : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, hcard]
      _ = A ^ (((1 : ℝ) / qR) * ((Nat.choose k 2 : ℕ) : ℝ)) := by
            exact (Real.rpow_mul hA_nonneg ((1 : ℝ) / qR)
              ((Nat.choose k 2 : ℕ) : ℝ)).symm
      _ = A ^ ((k : ℝ) / 2) := by
            congr 1
            have hchoose := Nat.cast_choose_two ℝ k
            have hq_sub : qR = (k : ℝ) - 1 := by
              dsimp [qR]
              rw [Nat.cast_sub (by omega)]
              simp
            rw [hchoose, hq_sub]
            have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have hq_ne : (k : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hq_ne]
  let u : ℝ := μ ^ 2 * (k : ℝ)
  have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
  have hu_le_one : u ≤ 1 := by simpa [u] using hμ
  have hexp_u_le : Real.exp u ≤ 1 + 2 * u := by
    have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    unfold ConvexOn at hconv
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu_le_one
    have hc := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      h1u hu_nonneg (by ring)
    have hc' : Real.exp u ≤ (1 - u) * 1 + u * Real.exp 1 := by
      simpa [smul_eq_mul, u] using hc
    nlinarith [Real.exp_one_lt_three, hu_nonneg, hu_le_one]
  have hexp_diff_le : Real.exp (μ ^ 2 * qR) - 1 ≤ 2 * u := by
    have hle_arg : μ ^ 2 * qR ≤ u := by
      dsimp [u]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
      dsimp [qR]
      exact_mod_cast Nat.sub_le k 1
    have hqle := Real.exp_le_exp.mpr hle_arg
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmreal_pos
  have hAle : A ≤ Real.exp
      ((2 * (k : ℝ) ^ 3 * μ ^ 2) / (m : ℝ) ^ 2) := by
    have hA_le : A ≤ 1 + pR ^ 2 * (2 * u) := by
      dsimp [A]
      have h1 := mul_le_mul_of_nonneg_left hexp_diff_le (sq_nonneg pR)
      linarith
    have hX_nonneg : 0 ≤ pR ^ 2 * (2 * u) := by
      exact mul_nonneg (sq_nonneg pR) (by positivity)
    have hadd := Real.add_one_le_exp (pR ^ 2 * (2 * u))
    have hA_exp : A ≤ Real.exp (pR ^ 2 * (2 * u)) := by linarith
    calc
      A ≤ Real.exp (pR ^ 2 * (2 * u)) := hA_exp
      _ = Real.exp ((2 * (k : ℝ) ^ 3 * μ ^ 2) / (m : ℝ) ^ 2) := by
            congr 1
            dsimp [pR, u]
            field_simp [hm_ne]
  have hA_pow_le :
      A ^ ((k : ℝ) / 2) ≤
        Real.exp (((k : ℝ) ^ 4 * μ ^ 2) / (m : ℝ) ^ 2) := by
    calc
      A ^ ((k : ℝ) / 2) ≤
          (Real.exp ((2 * (k : ℝ) ^ 3 * μ ^ 2) / (m : ℝ) ^ 2)) ^
            ((k : ℝ) / 2) :=
            Real.rpow_le_rpow hA_nonneg hAle (by positivity)
      _ = Real.exp
          (((2 * (k : ℝ) ^ 3 * μ ^ 2) / (m : ℝ) ^ 2) *
            ((k : ℝ) / 2)) := by
            rw [← Real.exp_mul]
      _ = Real.exp (((k : ℝ) ^ 4 * μ ^ 2) / (m : ℝ) ^ 2) := by
            congr 1
            field_simp [hm_ne]
  calc
    (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
        ∑ j ∈ J,
          (((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
              (Nat.choose m k : ℝ)) *
            Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ))) :=
          hintegral_hypergeom
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := hconvord
    _ = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * pR ^ j *
            (1 - pR) ^ (k - j) *
              Real.exp (μ ^ 2 * (Nat.choose j 2 : ℝ)) := by rfl
    _ ≤ ∏ S : ↥J2,
          (∫ ω : Fin k → Bool, |f S ω| ^ (pfin S)
            ∂(Measure.pi (fun _ : Fin k => μB))) ^ ((1 : ℝ) / (pfin S)) :=
          hfinner_ineq
    _ = A ^ ((k : ℝ) / 2) := hprod_rhs
    _ ≤ Real.exp (((k : ℝ) ^ 4 * μ ^ 2) / (m : ℝ) ^ 2) := hA_pow_le
  /- @proof-region region.target-node.session.f9d683a2b976650f end -/

end Statlib.Imported

