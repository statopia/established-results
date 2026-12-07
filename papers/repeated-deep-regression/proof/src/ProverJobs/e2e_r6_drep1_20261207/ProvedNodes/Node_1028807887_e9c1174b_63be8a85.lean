import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1028807887_e9c1174b : ∀ {Ωp : Type*} [MeasurableSpace Ωp] {𝒳 : Type*}
    {n m : ℕ} (μ : Measure Ωp)
    (ε : Ωp → Fin n → Fin m → ℝ) (U : Ωp → Fin n → 𝒳 → ℝ)
    
    (hNoiseIndep : iIndepFun (fun p : Fin n × Fin m => fun ω => ε ω p.1 p.2) μ)
    
    (hProcessIndep : iIndepFun (fun i : Fin n => fun ω => fun x : 𝒳 => U ω i x) μ)
    
    (hBlocks : ∃ Ns Ps : MeasurableSpace Ωp,
      (∀ i : Fin n,
        MeasurableSpace.comap (fun ω => fun j : Fin m => ε ω i j)
          (inferInstance : MeasurableSpace (Fin m → ℝ)) ≤ Ns) ∧
      (∀ i : Fin n,
        MeasurableSpace.comap (fun ω => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)) ≤ Ps) ∧
      Indep Ns Ps μ)
    
    (hPairMeas : ∀ i : Fin n,
      Measurable (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x)))),
    iIndepFun (fun i : Fin n => fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x))) μ := by
  /- @proof-region region.target-node.session.142be03f23252470 begin -/
  intro Ωp mΩ 𝒳 n m μ ε U hA hB hC hD
  obtain ⟨blockN, blockP, hNle, hPle, hIndep⟩ := hC
  set π : Fin n → Set (Set Ωp) := fun i =>
    {s | ∃ (W : Fin m → Set ℝ) (V : Set (𝒳 → ℝ)),
      (∀ j, MeasurableSet (W j)) ∧ MeasurableSet V ∧
      s = ((fun ω => fun j : Fin m => ε ω i j) ⁻¹' {f | ∀ j, f j ∈ W j}) ∩
          ((fun ω => fun x : 𝒳 => U ω i x) ⁻¹' V)}
    with hπ
  have hπpi : ∀ i, IsPiSystem (π i) := by
    intro i s1 hs1 s2 hs2
    rw [hπ] at hs1 hs2 ⊢
    obtain ⟨W1, V1, hW1, hV1, rfl⟩ := hs1
    obtain ⟨W2, V2, hW2, hV2, rfl⟩ := hs2
    intro _
    refine ⟨fun j => W1 j ∩ W2 j, V1 ∩ V2, fun j => (hW1 j).inter (hW2 j), hV1.inter hV2, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, forall_and]
    tauto
  have hcmR : ∀ (f : Ωp → ℝ) (m : MeasurableSpace ℝ) (t : Set ℝ), MeasurableSet[m] t →
      MeasurableSet[MeasurableSpace.comap f m] (f ⁻¹' t) :=
    fun f m t ht => MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩
  have hcmN : ∀ (f : Ωp → Fin m → ℝ) (m₁ : MeasurableSpace (Fin m → ℝ)) (t : Set (Fin m → ℝ)),
      MeasurableSet[m₁] t → MeasurableSet[MeasurableSpace.comap f m₁] (f ⁻¹' t) :=
    fun f m₁ t ht => MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩
  have hcmP : ∀ (f : Ωp → 𝒳 → ℝ) (m : MeasurableSpace (𝒳 → ℝ)) (t : Set (𝒳 → ℝ)),
      MeasurableSet[m] t → MeasurableSet[MeasurableSpace.comap f m] (f ⁻¹' t) :=
    fun f m t ht => MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩
  have hpi_apply_meas : ∀ (j : Fin m) (u : Set ℝ), MeasurableSet u →
      MeasurableSet[MeasurableSpace.comap (fun f : Fin m → ℝ => f j) (inferInstance : MeasurableSpace ℝ)]
        ((fun f : Fin m → ℝ => f j) ⁻¹' u) :=
    fun j u hu => MeasurableSpace.measurableSet_comap.mpr ⟨u, hu, rfl⟩
  have hpi2_apply_meas : ∀ (x : 𝒳) (u : Set ℝ), MeasurableSet u →
      MeasurableSet[MeasurableSpace.comap (fun f : 𝒳 → ℝ => f x) (inferInstance : MeasurableSpace ℝ)]
        ((fun f : 𝒳 → ℝ => f x) ⁻¹' u) :=
    fun x u hu => MeasurableSpace.measurableSet_comap.mpr ⟨u, hu, rfl⟩
  have hgenR : ∀ (f : Ωp → ℝ) (m : MeasurableSpace ℝ) (m' : MeasurableSpace Ωp),
      (∀ t : Set ℝ, MeasurableSet[m] t → MeasurableSet[m'] (f ⁻¹' t)) →
      MeasurableSpace.comap f m ≤ m' := by
    intro f m m' h
    rw [MeasurableSpace.le_def]
    rintro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact h t ht
  have hgenN : ∀ (f : Ωp → Fin m → ℝ) (m₁ : MeasurableSpace (Fin m → ℝ)) (m' : MeasurableSpace Ωp),
      (∀ t : Set (Fin m → ℝ), MeasurableSet[m₁] t → MeasurableSet[m'] (f ⁻¹' t)) →
      MeasurableSpace.comap f m₁ ≤ m' := by
    intro f m₁ m' h
    rw [MeasurableSpace.le_def]
    rintro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact h t ht
  have hgenP : ∀ (f : Ωp → 𝒳 → ℝ) (m : MeasurableSpace (𝒳 → ℝ)) (m' : MeasurableSpace Ωp),
      (∀ t : Set (𝒳 → ℝ), MeasurableSet[m] t → MeasurableSet[m'] (f ⁻¹' t)) →
      MeasurableSpace.comap f m ≤ m' := by
    intro f m m' h
    rw [MeasurableSpace.le_def]
    rintro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact h t ht
  have hpi_sup : (inferInstance : MeasurableSpace (Fin m → ℝ)) =
      ⨆ j, MeasurableSpace.comap (fun f : Fin m → ℝ => f j) (inferInstance : MeasurableSpace ℝ) := rfl
  have hpi2_sup : (inferInstance : MeasurableSpace (𝒳 → ℝ)) =
      ⨆ x, MeasurableSpace.comap (fun f : 𝒳 → ℝ => f x) (inferInstance : MeasurableSpace ℝ) := rfl
  have hcyl_meas : ∀ (W : Fin m → Set ℝ), (∀ j, MeasurableSet (W j)) →
      MeasurableSet {f : Fin m → ℝ | ∀ j, f j ∈ W j} := by
    intro W hW
    have h : {f : Fin m → ℝ | ∀ j, f j ∈ W j} = ⋂ j, (fun f : Fin m → ℝ => f j) ⁻¹' W j := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [h]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (hW j)
  have hNR_sup : ∀ i : Fin n, MeasurableSpace.comap (fun ω => fun j : Fin m => ε ω i j)
      (inferInstance : MeasurableSpace (Fin m → ℝ)) =
      ⨆ j, MeasurableSpace.comap (fun ω => ε ω i j) (inferInstance : MeasurableSpace ℝ) := by
    intro i
    rw [hpi_sup, MeasurableSpace.comap_iSup]
    refine iSup_congr fun j => le_antisymm ?_ ?_
    · refine hgenN (fun ω => fun j : Fin m => ε ω i j)
        (MeasurableSpace.comap (fun f : Fin m → ℝ => f j) (inferInstance : MeasurableSpace ℝ))
        (MeasurableSpace.comap (fun ω => ε ω i j) (inferInstance : MeasurableSpace ℝ)) ?_
      intro t ht
      obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
      exact hcmR (fun ω => ε ω i j) (inferInstance : MeasurableSpace ℝ) u hu
    · refine hgenR (fun ω => ε ω i j) (inferInstance : MeasurableSpace ℝ)
        (MeasurableSpace.comap (fun ω => fun j : Fin m => ε ω i j)
          (MeasurableSpace.comap (fun f : Fin m → ℝ => f j) (inferInstance : MeasurableSpace ℝ))) ?_
      intro u hu
      exact hcmN (fun ω => fun j : Fin m => ε ω i j)
        (MeasurableSpace.comap (fun f : Fin m → ℝ => f j) (inferInstance : MeasurableSpace ℝ))
        ((fun f : Fin m → ℝ => f j) ⁻¹' u)
        (hpi_apply_meas j u hu)
  have hUR_sup : ∀ i : Fin n, MeasurableSpace.comap (fun ω => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ)) =
      ⨆ x, MeasurableSpace.comap (fun ω => U ω i x) (inferInstance : MeasurableSpace ℝ) := by
    intro i
    rw [hpi2_sup, MeasurableSpace.comap_iSup]
    refine iSup_congr fun x => le_antisymm ?_ ?_
    · refine hgenP (fun ω => fun y : 𝒳 => U ω i y)
        (MeasurableSpace.comap (fun f : 𝒳 → ℝ => f x) (inferInstance : MeasurableSpace ℝ))
        (MeasurableSpace.comap (fun ω => U ω i x) (inferInstance : MeasurableSpace ℝ)) ?_
      intro t ht
      obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
      exact hcmR (fun ω => U ω i x) (inferInstance : MeasurableSpace ℝ) u hu
    · refine hgenR (fun ω => U ω i x) (inferInstance : MeasurableSpace ℝ)
        (MeasurableSpace.comap (fun ω => fun y : 𝒳 => U ω i y)
          (MeasurableSpace.comap (fun f : 𝒳 → ℝ => f x) (inferInstance : MeasurableSpace ℝ))) ?_
      intro u hu
      exact hcmP (fun ω => fun y : 𝒳 => U ω i y)
        (MeasurableSpace.comap (fun f : 𝒳 → ℝ => f x) (inferInstance : MeasurableSpace ℝ))
        ((fun f : 𝒳 → ℝ => f x) ⁻¹' u)
        (hpi2_apply_meas x u hu)
  have hπgen : ∀ i : Fin n,
      MeasurableSpace.comap (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x)))
        (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) =
        MeasurableSpace.generateFrom (π i) := by
    intro i
    have hpre_box : ∀ (W : Fin m → Set ℝ) (V : Set (𝒳 → ℝ)),
        (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x))) ⁻¹'
            ({f : Fin m → ℝ | ∀ j, f j ∈ W j} ×ˢ V)
          = ((fun ω => fun j : Fin m => ε ω i j) ⁻¹' {f | ∀ j, f j ∈ W j}) ∩
            ((fun ω => fun x : 𝒳 => U ω i x) ⁻¹' V) := by
      intro W V
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod]
    apply le_antisymm
    · rw [show (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) =
          MeasurableSpace.prod (inferInstance : MeasurableSpace (Fin m → ℝ))
            (inferInstance : MeasurableSpace (𝒳 → ℝ)) from rfl,
        MeasurableSpace.comap_prodMk, hNR_sup i, hUR_sup i]
      refine sup_le (iSup_le fun j => ?_) (iSup_le fun x => ?_)
      · refine hgenR (fun ω => ε ω i j) (inferInstance : MeasurableSpace ℝ)
          (MeasurableSpace.generateFrom (π i)) ?_
        intro A hA
        have hset : (fun ω => ε ω i j) ⁻¹' A =
            ((fun ω => fun j : Fin m => ε ω i j) ⁻¹'
                {f : Fin m → ℝ | ∀ k, f k ∈ (if k = j then A else Set.univ)}) ∩
              ((fun ω => fun x : 𝒳 => U ω i x) ⁻¹' Set.univ) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_univ, and_true]
          constructor
          · intro h k
            by_cases hk : k = j
            · subst hk; simpa using h
            · simp [hk]
          · intro h
            simpa using h j
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨fun k => if k = j then A else Set.univ, Set.univ, fun k => by
              by_cases hk : k = j
              · subst hk; simpa using hA
              · simp [hk],
            MeasurableSet.univ, hset⟩
      · refine hgenR (fun ω => U ω i x) (inferInstance : MeasurableSpace ℝ)
          (MeasurableSpace.generateFrom (π i)) ?_
        intro A hA
        have hset : (fun ω => U ω i x) ⁻¹' A =
            ((fun ω => fun j : Fin m => ε ω i j) ⁻¹'
                {f : Fin m → ℝ | ∀ k, f k ∈ (Set.univ : Set ℝ)}) ∩
              ((fun ω => fun y : 𝒳 => U ω i y) ⁻¹' ((fun f : 𝒳 → ℝ => f x) ⁻¹' A)) := by
          ext ω
          simp
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨fun _ => Set.univ, (fun f : 𝒳 → ℝ => f x) ⁻¹' A, fun k => MeasurableSet.univ,
            measurable_pi_apply x hA, hset⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨W, V, hW, hV, rfl⟩
      have hleN : MeasurableSpace.comap (fun ω => fun j : Fin m => ε ω i j)
          (inferInstance : MeasurableSpace (Fin m → ℝ)) ≤
          MeasurableSpace.comap (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x)))
            (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) := by
        rw [show (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) =
            MeasurableSpace.prod (inferInstance : MeasurableSpace (Fin m → ℝ))
              (inferInstance : MeasurableSpace (𝒳 → ℝ)) from rfl, MeasurableSpace.comap_prodMk]
        exact le_sup_left
      have hleP : MeasurableSpace.comap (fun ω => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)) ≤
          MeasurableSpace.comap (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x)))
            (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) := by
        rw [show (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ))) =
            MeasurableSpace.prod (inferInstance : MeasurableSpace (Fin m → ℝ))
              (inferInstance : MeasurableSpace (𝒳 → ℝ)) from rfl, MeasurableSpace.comap_prodMk]
        exact le_sup_right
      exact MeasurableSet.inter
        (hleN _ (hcmN (fun ω => fun j : Fin m => ε ω i j)
          (inferInstance : MeasurableSpace (Fin m → ℝ)) {f | ∀ j, f j ∈ W j} (hcyl_meas W hW)))
        (hleP _ (hcmP (fun ω => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)) V hV))
  have hπind : iIndepSets π μ := by
    classical
    intro S f hf
    have hwit : ∀ i : Fin n, ∃ (W : Fin m → Set ℝ) (V : Set (𝒳 → ℝ)),
        (∀ j, MeasurableSet (W j)) ∧ MeasurableSet V ∧
          (i ∈ S → f i = ((fun ω => fun j : Fin m => ε ω i j) ⁻¹' {g | ∀ j, g j ∈ W j}) ∩
            ((fun ω => fun x : 𝒳 => U ω i x) ⁻¹' V)) := by
      intro i
      by_cases hi : i ∈ S
      · have hmem : f i ∈ π i := hf i hi
        rw [hπ] at hmem
        obtain ⟨W, V, hW, hV, heq⟩ := hmem
        exact ⟨W, V, hW, hV, fun _ => heq⟩
      · exact ⟨fun _ => Set.univ, Set.univ, fun _ => MeasurableSet.univ, MeasurableSet.univ,
          fun h => absurd h hi⟩
    choose W V hW hV hfeq using hwit
    set c : Fin n → Fin m → Set Ωp := fun i j => (fun ω => ε ω i j) ⁻¹' (W i j) with hc
    set Bs : Fin n → Set Ωp := fun i => (fun ω => fun x : 𝒳 => U ω i x) ⁻¹' (V i) with hBs
    have hrow : ∀ i, ((fun ω => fun j : Fin m => ε ω i j) ⁻¹' {g | ∀ j, g j ∈ W i j}) = ⋂ j, c i j := by
      intro i
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iInter, hc]
    have hfS : ∀ i ∈ S, f i = (⋂ j, c i j) ∩ Bs i := by
      intro i hi
      rw [hfeq i hi, hrow i]
    have hInter : (⋂ i ∈ S, f i) = (⋂ i ∈ S, ⋂ j, c i j) ∩ (⋂ i ∈ S, Bs i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h2 := h i hi
          rw [hfS i hi, Set.mem_inter_iff, Set.mem_iInter] at h2
          exact h2.1
        · have h2 := h i hi
          rw [hfS i hi, Set.mem_inter_iff, Set.mem_iInter] at h2
          exact h2.2
      · rintro ⟨h1, h2⟩ i hi
        rw [hfS i hi, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨h1 i hi, h2 i hi⟩
    have hAmeas_i : ∀ i, MeasurableSet[blockN] (⋂ j, c i j) := by
      intro i
      rw [← hrow i]
      exact hNle i _ (hcmN (fun ω => fun j : Fin m => ε ω i j)
        (inferInstance : MeasurableSpace (Fin m → ℝ)) {g | ∀ j, g j ∈ W i j} (hcyl_meas (W i) (hW i)))
    have hBmeas_i : ∀ i, MeasurableSet[blockP] (Bs i) := by
      intro i
      exact hPle i _ (hcmP (fun ω => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ)) (V i) (hV i))
    have hAmeas : MeasurableSet[blockN] (⋂ i ∈ S, ⋂ j, c i j) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun (_ : i ∈ S) => hAmeas_i i
    have hBmeas : MeasurableSet[blockP] (⋂ i ∈ S, Bs i) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun (_ : i ∈ S) => hBmeas_i i
    have hcInter : ∀ T : Finset (Fin n),
        (⋂ p ∈ T ×ˢ (Finset.univ : Finset (Fin m)), c p.1 p.2) = ⋂ i ∈ T, ⋂ j, c i j := by
      intro T
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · intro h i hi j
        exact h (i, j) hi
      · intro h p hp
        exact h p.1 hp p.2
    have hnoise : ∀ T : Finset (Fin n),
        μ (⋂ p ∈ T ×ˢ (Finset.univ : Finset (Fin m)), c p.1 p.2)
          = ∏ p ∈ T ×ˢ (Finset.univ : Finset (Fin m)), μ (c p.1 p.2) := by
      intro T
      exact (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hA)
        (T ×ˢ (Finset.univ : Finset (Fin m))) (sets := fun p : Fin n × Fin m => W p.1 p.2)
        (fun p hp => hW p.1 p.2)
    have hprodT : ∀ T : Finset (Fin n),
        (∏ p ∈ T ×ˢ (Finset.univ : Finset (Fin m)), μ (c p.1 p.2))
          = ∏ i ∈ T, ∏ j, μ (c i j) := by
      intro T
      rw [Finset.prod_product]
    have hrowfac : ∀ i, μ (⋂ j, c i j) = ∏ j, μ (c i j) := by
      intro i
      have h1 := hnoise ({i} : Finset (Fin n))
      rw [hcInter ({i} : Finset (Fin n))] at h1
      rw [hprodT ({i} : Finset (Fin n))] at h1
      simpa using h1
    have hnoiseFac : μ (⋂ i ∈ S, ⋂ j, c i j) = ∏ i ∈ S, μ (⋂ j, c i j) := by
      have h1 := hnoise S
      rw [hcInter S] at h1
      rw [hprodT S] at h1
      rw [h1]
      exact Finset.prod_congr rfl fun i _ => (hrowfac i).symm
    have hprocFac : μ (⋂ i ∈ S, Bs i) = ∏ i ∈ S, μ (Bs i) := by
      exact (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hB) S
        (sets := fun i : Fin n => V i) (fun i hi => hV i)
    have hindep_apply : ∀ (s t : Set Ωp), MeasurableSet[blockN] s → MeasurableSet[blockP] t →
        μ (s ∩ t) = μ s * μ t := by
      intro s t hs ht
      have h := hIndep s t hs ht
      simpa using h
    have hpoint : ∀ i ∈ S, μ (f i) = μ (⋂ j, c i j) * μ (Bs i) := by
      intro i hi
      rw [hfS i hi]
      exact hindep_apply _ _ (hAmeas_i i) (hBmeas_i i)
    have hfinal : μ (⋂ i ∈ S, f i) = ∏ i ∈ S, μ (f i) := by
      calc μ (⋂ i ∈ S, f i) = μ ((⋂ i ∈ S, ⋂ j, c i j) ∩ (⋂ i ∈ S, Bs i)) := by rw [hInter]
        _ = μ (⋂ i ∈ S, ⋂ j, c i j) * μ (⋂ i ∈ S, Bs i) := hindep_apply _ _ hAmeas hBmeas
        _ = (∏ i ∈ S, μ (⋂ j, c i j)) * (∏ i ∈ S, μ (Bs i)) := by rw [hnoiseFac, hprocFac]
        _ = ∏ i ∈ S, μ (f i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i hi => (hpoint i hi).symm
    simpa using hfinal
  have hmain : iIndep (fun i : Fin n =>
      MeasurableSpace.comap (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x)))
        (inferInstance : MeasurableSpace ((Fin m → ℝ) × (𝒳 → ℝ)))) μ :=
    iIndepSets.iIndep (fun i => (hD i).comap_le) π hπpi hπgen hπind
  exact hmain
  /- @proof-region region.target-node.session.142be03f23252470 end -/

end

end Statlib.Imported

