import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem cond_exp_enlarge_sigma_of_pair_indep_b9d8c8e2 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (beta : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2),
    (∀ (i : Fin n) (f : ℝ × (Fin d → ℝ) → ℝ), Measurable f →
      Integrable (fun ω => f (Y i ω, X i ω)) μ →
      condExp (⨆ j : Fin n,
          MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => f (Y i ω, X i ω))
      =ᵐ[μ]
      condExp (MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => f (Y i ω, X i ω))) ∧
    (∀ (i : Fin n), Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ →
      condExp (MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0 →
      condExp (⨆ j : Fin n,
          MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0) ∧
    (∀ (i : Fin n), Integrable (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) μ →
      condExp (⨆ j : Fin n,
          MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta)
      =ᵐ[μ]
      condExp (MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta)) := by
  /- @proof-region region.target-node.session.c9e61c79a7b4f75b begin -/
  intro Ω mΩ μ _ n d hn hd Y X betaStar hY hX hiind beta hbeta1 hbeta2
  have hn' : 0 < n := hn
  have hd' : 0 < d := hd
  have hmain : ∀ (i : Fin n) (f : ℝ × (Fin d → ℝ) → ℝ), Measurable f →
      Integrable (fun ω => f (Y i ω, X i ω)) μ →
      condExp (⨆ j : Fin n,
          MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => f (Y i ω, X i ω))
      =ᵐ[μ]
      condExp (MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => f (Y i ω, X i ω)) := by
    intro i f hf hInt
    let Z : Fin n → Ω → ℝ × (Fin d → ℝ) := fun j ω => (Y j ω, X j ω)
    have hZ_meas : ∀ j, Measurable (Z j) := fun j =>
      Measurable.prod (f := Z j) (hY j) (hX j)
    let T : Finset (Fin n) := Finset.univ.erase i
    have hdisj : Disjoint ({i} : Finset (Fin n)) T := by simp [T]
    have hblock := hiind.indepFun_finset ({i} : Finset (Fin n)) T hdisj hZ_meas
    let R : Ω → (↥T → ℝ × (Fin d → ℝ)) := fun ω k => Z (k : Fin n) ω
    let φ : (↥({i} : Finset (Fin n)) → ℝ × (Fin d → ℝ)) → ℝ × (Fin d → ℝ) :=
      fun z => z ⟨i, by simp⟩
    have hφ : Measurable φ := measurable_pi_apply _
    have hpair_rest : Z i ⟂ᵢ[μ] R := by
      simpa [R, φ, Z, Function.comp_def] using hblock.comp hφ measurable_id
    have hIndZ_R : Indep (MeasurableSpace.comap (Z i) inferInstance)
        (MeasurableSpace.comap R inferInstance) μ :=
      (IndepFun_iff_Indep (Z i) R μ).mp hpair_rest
    let H : MeasurableSpace Ω :=
      ⨆ k : ↥T, MeasurableSpace.comap (X (k : Fin n))
        (inferInstance : MeasurableSpace (Fin d → ℝ))
    have hH_le_R : H ≤ MeasurableSpace.comap R inferInstance := by
      refine iSup_le ?_
      intro k
      have hproj : Measurable (fun z : (↥T → ℝ × (Fin d → ℝ)) => (z k).2) :=
        measurable_snd.comp (measurable_pi_apply k)
      have hle := MeasurableSpace.comap_mono (g := R)
        ((measurable_iff_comap_le).mp hproj)
      rw [MeasurableSpace.comap_comp] at hle
      simpa [R, Z] using hle
    have hIndZ_H : Indep (MeasurableSpace.comap (Z i) inferInstance) H μ := by
      refine (Indep_iff _ _ μ).mpr ?_
      intro s t hs ht
      exact (Indep_iff _ _ μ).mp hIndZ_R s t hs (hH_le_R t ht)
    let mi : MeasurableSpace Ω :=
      MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))
    have hXi_le_Z : mi ≤ MeasurableSpace.comap (Z i) inferInstance := by
      have hle := MeasurableSpace.comap_mono (g := Z i)
        ((measurable_iff_comap_le).mp
          (measurable_snd : Measurable (fun z : ℝ × (Fin d → ℝ) => z.2)))
      rw [MeasurableSpace.comap_comp] at hle
      simpa [Z, mi] using hle
    have hIndmi_H : Indep mi H μ := by
      refine (Indep_iff _ _ μ).mpr ?_
      intro s t hs ht
      exact (Indep_iff _ _ μ).mp hIndZ_H s t (hXi_le_Z s hs) ht
    let F : Ω → ℝ := fun ω => f (Y i ω, X i ω)
    have hF_int : Integrable F μ := hInt
    let M : Ω → ℝ := condExp mi μ F
    have hM_int : Integrable M μ := integrable_condExp
    have hF_comap : MeasurableSpace.comap F (inferInstance : MeasurableSpace ℝ) ≤
        MeasurableSpace.comap (Z i) inferInstance := by
      have hf_comap : MeasurableSpace.comap f
          (inferInstance : MeasurableSpace ℝ) ≤
          (inferInstance : MeasurableSpace (ℝ × (Fin d → ℝ))) :=
        (measurable_iff_comap_le).mp hf
      have hle := MeasurableSpace.comap_mono (g := Z i) hf_comap
      rw [MeasurableSpace.comap_comp] at hle
      simpa [F, Z, Function.comp_def] using hle
    have hF_strong_Z : StronglyMeasurable[MeasurableSpace.comap (Z i) inferInstance] F :=
      (Measurable.stronglyMeasurable (f := F) ((measurable_iff_comap_le).mpr hF_comap))
    have hM_strong_mi : StronglyMeasurable[mi] M := stronglyMeasurable_condExp
    let S : Set (Set Ω) :=
      {t | ∃ B : Fin n → Set (Fin d → ℝ),
        (∀ j, MeasurableSet (B j)) ∧ t = ⋂ j, X j ⁻¹' B j}
    have hS_pi : IsPiSystem S := by
      rintro t₁ ht₁ t₂ ht₂
      rcases ht₁ with ⟨B₁, hB₁, rfl⟩
      rcases ht₂ with ⟨B₂, hB₂, rfl⟩
      intro _
      refine ⟨fun j => B₁ j ∩ B₂ j, fun j => (hB₁ j).inter (hB₂ j), ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨h₁, h₂⟩ j
        exact ⟨h₁ j, h₂ j⟩
      · intro h
        exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    let mTop : MeasurableSpace Ω :=
      ⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))
    have hgen : mTop = MeasurableSpace.generateFrom S := by
      apply le_antisymm
      · refine iSup_le ?_
        intro j t ht
        rcases ht with ⟨B, hB, rfl⟩
        let B' : Fin n → Set (Fin d → ℝ) :=
          fun k => if k = j then B else Set.univ
        have hmem : X j ⁻¹' B ∈ S := by
          refine ⟨B', ?_, ?_⟩
          · intro k
            by_cases hk : k = j
            · simp [B', hk, hB]
            · simp [B', hk]
          · ext ω
            simp only [B', Set.mem_preimage, Set.mem_iInter]
            constructor
            · intro hω k
              by_cases hk : k = j
              · simpa [hk] using hω
              · simp [hk]
            · intro hω
              simpa using hω j
        exact MeasurableSpace.measurableSet_generateFrom hmem
      · refine MeasurableSpace.generateFrom_le ?_
        intro t ht
        rcases ht with ⟨B, hB, rfl⟩
        refine MeasurableSet.iInter ?_
        intro j
        have hpre : MeasurableSet[MeasurableSpace.comap (X j)
            (inferInstance : MeasurableSpace (Fin d → ℝ))] (X j ⁻¹' B j) :=
          ⟨B j, hB j, rfl⟩
        exact (le_iSup (fun j : Fin n => MeasurableSpace.comap (X j)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) j) _ hpre
    have hH_le_top : H ≤ mΩ := by
      refine iSup_le ?_
      intro k t ht
      rcases ht with ⟨B, hB, rfl⟩
      exact hX (k : Fin n) hB
    have hmi_le_top : mi ≤ mΩ := by
      intro s hs
      rcases hs with ⟨B, hB, rfl⟩
      exact hX i hB
    have hfactor : ∀ (m : MeasurableSpace Ω),
        m ≤ mΩ → Indep m H μ →
        ∀ (G : Ω → ℝ), Integrable G μ → StronglyMeasurable[m] G →
        ∀ C : Set Ω, MeasurableSet[H] C →
          ∫ x in C, G x ∂μ = μ.real C * ∫ x, G x ∂μ := by
      intro m hm hinG G hG_int hG_strong C hC
      have hce := condExp_indep_eq hm hH_le_top (f := G) hG_strong hinG
      have hC_amb : MeasurableSet[mΩ] C := hH_le_top C hC
      calc
        ∫ x in C, G x ∂μ
            = ∫ x in C, condExp H μ G x ∂μ :=
              (setIntegral_condExp hH_le_top hG_int hC).symm
        _ = ∫ x in C, (fun _ => ∫ x, G x ∂μ) x ∂μ := by
              refine setIntegral_congr_ae hC_amb ?_
              exact hce.mono (fun x hx _ => hx)
        _ = μ.real C * ∫ x, G x ∂μ := by
              rw [setIntegral_const, smul_eq_mul]
    have hmTop_le_top : mTop ≤ mΩ := by
      refine iSup_le ?_
      intro j t ht
      rcases ht with ⟨B, hB, rfl⟩
      exact hX j hB
    have h_empty : ∫ x in (∅ : Set Ω), F x ∂μ = ∫ x in (∅ : Set Ω), M x ∂μ := by
      simp
    have h_total : ∫ x, F x ∂μ = ∫ x, M x ∂μ := by
      simpa [M] using (setIntegral_condExp hmi_le_top hF_int
        (MeasurableSet.univ : MeasurableSet[mi] (Set.univ))).symm
    have h_basic : ∀ (t : Set Ω), t ∈ S →
        ∫ x in t, F x ∂μ = ∫ x in t, M x ∂μ := by
      rintro t ⟨B, hB, rfl⟩
      let A : Set Ω := X i ⁻¹' B i
      let C : Set Ω := ⋂ j : ↥T, X (j : Fin n) ⁻¹' B (j : Fin n)
      have hA_mi : MeasurableSet[mi] A := ⟨B i, hB i, rfl⟩
      have hA_amb : MeasurableSet[mΩ] A := hmi_le_top A hA_mi
      have hA_Z : MeasurableSet[MeasurableSpace.comap (Z i) inferInstance] A :=
        hXi_le_Z A hA_mi
      have hC_H : MeasurableSet[H] C := by
        refine MeasurableSet.iInter ?_
        intro j
        have hpre : MeasurableSet[MeasurableSpace.comap (X (j : Fin n))
            (inferInstance : MeasurableSpace (Fin d → ℝ))]
            (X (j : Fin n) ⁻¹' B (j : Fin n)) :=
          ⟨B (j : Fin n), hB (j : Fin n), rfl⟩
        exact (le_iSup (fun k : ↥T => MeasurableSpace.comap (X (k : Fin n))
          (inferInstance : MeasurableSpace (Fin d → ℝ))) j) _ hpre
      have ht_eq : (⋂ j : Fin n, X j ⁻¹' B j) = A ∩ C := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, A, C]
        constructor
        · intro h
          exact ⟨h i, fun j => h (j : Fin n)⟩
        · rintro ⟨hi, hrest⟩ j
          by_cases hj : j = i
          · simpa [hj] using hi
          · have hjT : j ∈ T := by simp [T, hj]
            exact hrest ⟨j, hjT⟩
      let GF : Ω → ℝ := A.indicator F
      let GM : Ω → ℝ := A.indicator M
      have hGF_int : Integrable GF μ := hF_int.indicator hA_amb
      have hGM_int : Integrable GM μ := hM_int.indicator hA_amb
      have hGF_strong : StronglyMeasurable[MeasurableSpace.comap (Z i) inferInstance] GF :=
        hF_strong_Z.indicator hA_Z
      have hGM_strong : StronglyMeasurable[mi] GM :=
        hM_strong_mi.indicator hA_mi
      have hGF_fac := hfactor (MeasurableSpace.comap (Z i) inferInstance)
        ((measurable_iff_comap_le).mp (hZ_meas i)) hIndZ_H
        GF hGF_int hGF_strong C hC_H
      have hGM_fac := hfactor mi hmi_le_top hIndmi_H
        GM hGM_int hGM_strong C hC_H
      have hFt : ∫ x in (A ∩ C), F x ∂μ = ∫ x in C, GF x ∂μ := by
        symm
        simpa [GF, Set.inter_comm] using
          (setIntegral_indicator (f := F) (s := C) (t := A) hA_amb)
      have hMt : ∫ x in (A ∩ C), M x ∂μ = ∫ x in C, GM x ∂μ := by
        symm
        simpa [GM, Set.inter_comm] using
          (setIntegral_indicator (f := M) (s := C) (t := A) hA_amb)
      have hGF_eq : ∫ x, GF x ∂μ = ∫ x in A, F x ∂μ :=
        integral_indicator (f := F) hA_amb
      have hGM_eq : ∫ x, GM x ∂μ = ∫ x in A, M x ∂μ :=
        integral_indicator (f := M) hA_amb
      have hA_eq : ∫ x in A, F x ∂μ = ∫ x in A, M x ∂μ :=
        (setIntegral_condExp hmi_le_top hF_int hA_mi).symm
      calc
        ∫ x in (⋂ j : Fin n, X j ⁻¹' B j), F x ∂μ
            = ∫ x in A ∩ C, F x ∂μ := by rw [ht_eq]
        _ = ∫ x in C, GF x ∂μ := hFt
        _ = μ.real C * ∫ x, GF x ∂μ := hGF_fac
        _ = μ.real C * ∫ x, GM x ∂μ := by
              rw [hGF_eq, hA_eq, ← hGM_eq]
        _ = ∫ x in C, GM x ∂μ := hGM_fac.symm
        _ = ∫ x in A ∩ C, M x ∂μ := hMt.symm
        _ = ∫ x in (⋂ j : Fin n, X j ⁻¹' B j), M x ∂μ := by rw [ht_eq]
    have hPall : ∀ t : Set Ω, MeasurableSet[mTop] t →
        ∫ x in t, F x ∂μ = ∫ x in t, M x ∂μ :=
      MeasurableSpace.induction_on_inter (m := mTop)
        (C := fun s _ => ∫ x in s, F x ∂μ = ∫ x in s, M x ∂μ)
        hgen hS_pi h_empty h_basic
        (by
          intro t htm hP
          have htc_amb : MeasurableSet[mΩ] t := hmTop_le_top t htm
          have hFc := setIntegral_compl (f := F) (μ := μ) htc_amb hF_int
          have hMc := setIntegral_compl (f := M) (μ := μ) htc_amb hM_int
          rw [hFc, hMc, hP, h_total])
        (by
          intro fseq hdisj hfm hP
          have hfm_amb : ∀ i, MeasurableSet[mΩ] (fseq i) :=
            fun i => hmTop_le_top (fseq i) (hfm i)
          have hF_union := integral_iUnion (f := F) (μ := μ) (s := fseq)
            hfm_amb hdisj hF_int.integrableOn
          have hM_union := integral_iUnion (f := M) (μ := μ) (s := fseq)
            hfm_amb hdisj hM_int.integrableOn
          rw [hF_union, hM_union]
          exact tsum_congr fun i => hP i)
    have hmi_le_mTop : mi ≤ mTop :=
      le_iSup (fun j : Fin n => MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) i
    have hM_strong_top : StronglyMeasurable[mTop] M :=
      hM_strong_mi.mono hmi_le_mTop
    have hae : M =ᵐ[μ] condExp mTop μ F := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hmTop_le_top hF_int ?_ ?_
        hM_strong_top.aestronglyMeasurable
      · intro s hs hμs
        exact hM_int.integrableOn
      · intro s hs hμs
        exact (hPall s hs).symm
    simpa [M, mTop, F] using hae.symm
  constructor
  · exact hmain
  constructor
  · intro i hInt hzero
    have hcont_resid : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        resid p.1 p.2 betaStar) := by
      unfold resid
      exact continuous_fst.sub (Continuous.dotProduct continuous_snd continuous_const)
    let f1 : ℝ × (Fin d → ℝ) → ℝ := fun p => resid p.1 p.2 betaStar
    have hf1 : Measurable f1 := hcont_resid.measurable
    have heq := hmain i f1 hf1 (by simpa [f1] using hInt)
    have heq' : condExp (⨆ j : Fin n,
          MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
          (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ]
        condExp (MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
          (fun ω => resid (Y i ω) (X i ω) betaStar) := by
      simpa [f1, resid] using heq
    exact heq'.trans hzero
  · intro i hInt
    have hcont_resid : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        resid p.1 p.2 betaStar) := by
      unfold resid
      exact continuous_fst.sub (Continuous.dotProduct continuous_snd continuous_const)
    have hcont_abs : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        |resid p.1 p.2 betaStar|) := hcont_resid.abs
    let fβ : ℝ × (Fin d → ℝ) → ℝ :=
      fun p => |resid p.1 p.2 betaStar| ^ beta
    have hcont_fβ : Continuous fβ := by
      unfold fβ
      exact hcont_abs.rpow_const (fun _ => Or.inr (by linarith))
    have hfβ : Measurable fβ := hcont_fβ.measurable
    have heq := hmain i fβ hfβ (by simpa [fβ] using hInt)
    simpa [fβ, resid] using heq
  /- @proof-region region.target-node.session.c9e61c79a7b4f75b end -/

end Statlib.Imported

