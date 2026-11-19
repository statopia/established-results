import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3657822579_995e5e36 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (n : ℕ) (V : Fin n → Fin d)
    (l : List (Fin d)) (hl : l.Nodup) (y : Fin d → ℝ)
    (hint : ∀ v : Fin d → ℝ, (∀ j ∈ l, |v j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → v j = 0) →
      ∀ k : Fin d, (k ∈ l ∨ ∃ i : Fin n, V i = k) → 0 < (y + v) k ∧ (y + v) k < 1)
    (L : List (Fin d)) (δ : Fin d → ℝ) (u : (Fin d → ℝ) → ℝ)
    (hL : L.Nodup) (hLl : ∀ k ∈ L, k ∈ l)
    (hdelta : ∀ j : Fin d, |δ j| ≤ |h j| / 2)
    (hdelta_off : ∀ j : Fin d, j ∉ l → δ j = 0)
    (hdelta_L : ∀ j : Fin d, j ∈ L → δ j = 0)
    (hu : ∀ w : Fin d → ℝ, (∀ j : Fin d, |w j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → w j = 0) →
      ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d) (y + w))
    (v : Fin d → ℝ)
    (hv : ∀ j : Fin d, |(δ + v) j| ≤ |h j| / 2)
    (hv_off : ∀ j : Fin d, j ∉ l → v j = 0)
    (hv_L : ∀ j : Fin d, j ∈ L → v j = 0),
    ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (Statlib.Imported.IntermediateMixed.iterHolderDelta h L u)
      (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) := by
  /- @proof-region region.target-node.session.55c8b70d0da00ddc begin -/
  intro d hd h n V l hl y hint L
  induction L with
  | nil =>
      intro δ u hL hLl hdelta hdelta_off hdelta_L hu v hv hv_off hv_L
      have hoff : ∀ j : Fin d, j ∉ l → (δ + v) j = 0 := by
        intro j hj
        simp [hdelta_off j hj, hv_off j hj]
      simpa [Statlib.Imported.IntermediateMixed.iterHolderDelta, add_assoc] using hu (δ + v) hv hoff
  | cons a L' ih =>
      intro δ u hL hLl hdelta hdelta_off hdelta_L hu v hv hv_off hv_L
      have ha_not : a ∉ L' := (List.nodup_cons.mp hL).1
      have hL' : L'.Nodup := (List.nodup_cons.mp hL).2
      have hLl' : ∀ k ∈ L', k ∈ l := fun k hk => hLl k (List.mem_cons.mpr (Or.inr hk))
      have hdelta_a : δ a = 0 := hdelta_L a (List.mem_cons.mpr (Or.inl rfl))
      have hdelta_L' : ∀ j : Fin d, j ∈ L' → δ j = 0 :=
        fun j hj => hdelta_L j (List.mem_cons.mpr (Or.inr hj))
      have hv_a : v a = 0 := hv_L a (List.mem_cons.mpr (Or.inl rfl))
      have hv_L' : ∀ j : Fin d, j ∈ L' → v j = 0 :=
        fun j hj => hv_L j (List.mem_cons.mpr (Or.inr hj))
      have hmem_l : a ∈ l := hLl a (List.mem_cons.mpr (Or.inl rfl))
      have habs2 : ∀ x : ℝ, |x / 2| = |x| / 2 := by
        intro x
        rw [abs_div]
        norm_num
      set u' : (Fin d → ℝ) → ℝ := Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u with hu'eq
      set e : Fin d → ℝ := (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ) with heq
      have he_self : e a = h a / 2 := by
        rw [heq]
        simp [Pi.single]
      have he_ne : ∀ j : Fin d, j ≠ a → e j = 0 := by
        intro j hj
        rw [heq]
        simp [Pi.single, hj]
      have cube_mp : ∀ x : Fin d → ℝ,
          x ∈ Statlib.Imported.IntermediateMixed.unitCube d → (∀ j : Fin d, 0 ≤ x j) ∧ (∀ j : Fin d, x j ≤ 1) := by
        intro x hx
        rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc] at hx
        exact ⟨fun j => by simpa using hx.1 j, fun j => by simpa using hx.2 j⟩
      have cube_mpr : ∀ x : Fin d → ℝ, (∀ j : Fin d, 0 ≤ x j) →
          (∀ j : Fin d, x j ≤ 1) → x ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
        intro x h1 h2
        rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
        exact ⟨fun j => by simpa using h1 j, fun j => by simpa using h2 j⟩
      have hgeom : ∀ (ε w : Fin d → ℝ), (∀ j : Fin d, j ≠ a → ε j = 0) →
          0 < w a → w a < 1 → 0 < (w - ε) a → (w - ε) a < 1 →
          (fun y : Fin d → ℝ => y + ε) '' (Statlib.Imported.IntermediateMixed.unitCube d) =ᶠ[nhds w] (Statlib.Imported.IntermediateMixed.unitCube d) := by
        intro ε w hε h1 h2 h3 h4
        have hcont : Continuous fun x : Fin d → ℝ => (x - ε) a := by
          have hc1 : Continuous fun x : Fin d → ℝ => x a := continuous_apply a
          have hc2 : Continuous (fun _ : Fin d → ℝ => ε a) := continuous_const
          have hc3 : Continuous fun x : Fin d → ℝ => x a - ε a := hc1.sub hc2
          simpa using hc3
        have hA : {x : Fin d → ℝ | 0 < x a} ∈ nhds w :=
          IsOpen.mem_nhds (isOpen_Ioi.preimage (continuous_apply a)) h1
        have hB : {x : Fin d → ℝ | x a < 1} ∈ nhds w :=
          IsOpen.mem_nhds (isOpen_Iio.preimage (continuous_apply a)) h2
        have hC : {x : Fin d → ℝ | 0 < (x - ε) a} ∈ nhds w :=
          IsOpen.mem_nhds (isOpen_Ioi.preimage hcont) h3
        have hD : {x : Fin d → ℝ | (x - ε) a < 1} ∈ nhds w :=
          IsOpen.mem_nhds (isOpen_Iio.preimage hcont) h4
        filter_upwards [hA, hB, hC, hD] with x hx1 hx2 hx3 hx4
        refine propext ⟨?_, ?_⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hz1, hz2⟩ := cube_mp z hz
          exact cube_mpr _
            (fun j => by
              by_cases hja : j = a
              · rw [hja]; exact le_of_lt hx1
              · have hh : (z + ε) j = z j := by simp [hε j hja]
                simpa only [hh] using hz1 j)
            (fun j => by
              by_cases hja : j = a
              · rw [hja]; exact le_of_lt hx2
              · have hh : (z + ε) j = z j := by simp [hε j hja]
                simpa only [hh] using hz2 j)
        · intro hx
          obtain ⟨hxc1, hxc2⟩ := cube_mp x hx
          refine ⟨x - ε, ?_, ?_⟩
          · exact cube_mpr _
              (fun j => by
                by_cases hja : j = a
                · rw [hja]; exact le_of_lt hx3
                · have hh : (x - ε) j = x j := by simp [hε j hja]
                  simpa only [hh] using hxc1 j)
              (fun j => by
                by_cases hja : j = a
                · rw [hja]; exact le_of_lt hx4
                · have hh : (x - ε) j = x j := by simp [hε j hja]
                  simpa only [hh] using hxc2 j)
          · simp
      have hb_off : ∀ j : Fin d, j ∉ l → (δ + v) j = 0 := by
        intro j hj
        simp [hdelta_off j hj, hv_off j hj]
      have hb_m : ∀ j : Fin d, |(δ + (v - e)) j| ≤ |h j| / 2 := by
        intro j
        by_cases hja : j = a
        · rw [hja]
          have h1 : (δ + (v - e)) a = -(h a / 2) := by
            simp [hdelta_a, hv_a, he_self]
          rw [h1, abs_neg, habs2]
        · have h1 : (δ + (v - e)) j = (δ + v) j := by
            simp [he_ne j hja]
          rw [h1]; exact hv j
      have hb_p : ∀ j : Fin d, |(δ + (v + e)) j| ≤ |h j| / 2 := by
        intro j
        by_cases hja : j = a
        · rw [hja]
          have h1 : (δ + (v + e)) a = h a / 2 := by
            simp [hdelta_a, hv_a, he_self]
          rw [h1, habs2]
        · have h1 : (δ + (v + e)) j = (δ + v) j := by
            simp [he_ne j hja]
          rw [h1]; exact hv j
      have hoff_m : ∀ j : Fin d, j ∉ l → (v - e) j = 0 := by
        intro j hj
        have hja : j ≠ a := fun hh => hj (hh ▸ hmem_l)
        simp [hv_off j hj, he_ne j hja]
      have hoff_p : ∀ j : Fin d, j ∉ l → (v + e) j = 0 := by
        intro j hj
        have hja : j ≠ a := fun hh => hj (hh ▸ hmem_l)
        simp [hv_off j hj, he_ne j hja]
      have hL'_m : ∀ j : Fin d, j ∈ L' → (v - e) j = 0 := by
        intro j hj
        have hja : j ≠ a := fun hh => ha_not (hh ▸ hj)
        simp [hv_L' j hj, he_ne j hja]
      have hL'_p : ∀ j : Fin d, j ∈ L' → (v + e) j = 0 := by
        intro j hj
        have hja : j ≠ a := fun hh => ha_not (hh ▸ hj)
        simp [hv_L' j hj, he_ne j hja]
      have hreg0 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u' (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) := by
        have h := ih δ u hL' hLl' hdelta hdelta_off hdelta_L' hu v hv hv_off hv_L'
        simpa [u'] using h
      have hregm : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u' (Statlib.Imported.IntermediateMixed.unitCube d)
          (((y + δ) + v) + (-e)) := by
        have h := ih δ u hL' hLl' hdelta hdelta_off hdelta_L' hu (v - e) hb_m hoff_m hL'_m
        simpa [u', sub_eq_add_neg, add_assoc] using h
      have hregp : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u' (Statlib.Imported.IntermediateMixed.unitCube d)
          (((y + δ) + v) + e) := by
        have h := ih δ u hL' hLl' hdelta hdelta_off hdelta_L' hu (v + e) hb_p hoff_p hL'_p
        simpa [u', add_assoc] using h
      have hinth0 : 0 < (y + (δ + v)) a ∧ (y + (δ + v)) a < 1 :=
        hint (δ + v) (fun j _ => hv j) hb_off a (Or.inl hmem_l)
      have hintm : 0 < (y + (δ + (v - e))) a ∧ (y + (δ + (v - e))) a < 1 :=
        hint (δ + (v - e)) (fun j _ => hb_m j)
          (fun j hj => by simp [hdelta_off j hj, hoff_m j hj]) a (Or.inl hmem_l)
      have hintp : 0 < (y + (δ + (v + e))) a ∧ (y + (δ + (v + e))) a < 1 :=
        hint (δ + (v + e)) (fun j _ => hb_p j)
          (fun j hj => by simp [hdelta_off j hj, hoff_p j hj]) a (Or.inl hmem_l)
      have hwm_lo : 0 < (((y + δ) + v) + (-e)) a := by
        simpa [sub_eq_add_neg, add_assoc] using hintm.1
      have hwm_hi : (((y + δ) + v) + (-e)) a < 1 := by
        simpa [sub_eq_add_neg, add_assoc] using hintm.2
      have hzm_lo : 0 < ((((y + δ) + v) + (-e)) - (-e)) a := by
        simpa [sub_eq_add_neg, add_assoc] using hinth0.1
      have hzm_hi : ((((y + δ) + v) + (-e)) - (-e)) a < 1 := by
        simpa [sub_eq_add_neg, add_assoc] using hinth0.2
      have hwp_lo : 0 < (((y + δ) + v) + e) a := by
        simpa [add_assoc] using hintp.1
      have hwp_hi : (((y + δ) + v) + e) a < 1 := by
        simpa [add_assoc] using hintp.2
      have hzp_lo : 0 < ((((y + δ) + v) + e) - e) a := by
        simpa [sub_eq_add_neg, add_assoc] using hinth0.1
      have hzp_hi : ((((y + δ) + v) + e) - e) a < 1 := by
        simpa [sub_eq_add_neg, add_assoc] using hinth0.2
      have hgeo_m : (fun y : Fin d → ℝ => y + (-e)) '' (Statlib.Imported.IntermediateMixed.unitCube d)
          =ᶠ[nhds (((y + δ) + v) + (-e))] (Statlib.Imported.IntermediateMixed.unitCube d) :=
        hgeom (-e) (((y + δ) + v) + (-e)) (fun j hj => by simp [he_ne j hj])
          hwm_lo hwm_hi hzm_lo hzm_hi
      have hgeo_p : (fun y : Fin d → ℝ => y + e) '' (Statlib.Imported.IntermediateMixed.unitCube d)
          =ᶠ[nhds (((y + δ) + v) + e)] (Statlib.Imported.IntermediateMixed.unitCube d) :=
        hgeom e (((y + δ) + v) + e) (fun j hj => by simp [he_ne j hj])
          hwp_lo hwp_hi hzp_lo hzp_hi
      have hgm : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u'
          ((fun y : Fin d → ℝ => y + (-e)) '' (Statlib.Imported.IntermediateMixed.unitCube d)) (((y + δ) + v) + (-e)) :=
        (contDiffWithinAt_congr_set hgeo_m).mpr hregm
      have hgp : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u'
          ((fun y : Fin d → ℝ => y + e) '' (Statlib.Imported.IntermediateMixed.unitCube d)) (((y + δ) + v) + e) :=
        (contDiffWithinAt_congr_set hgeo_p).mpr hregp
      have hfm : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x : Fin d → ℝ => x + (-e)) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        (contDiff_id.add contDiff_const).contDiffWithinAt
      have hfp : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x : Fin d → ℝ => x + e) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        (contDiff_id.add contDiff_const).contDiffWithinAt
      have hcompm : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x => u' (x + (-e))) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        ContDiffWithinAt.comp (((y + δ) + v)) hgm hfm (fun x hx => ⟨x, hx, rfl⟩)
      have hcompp : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x => u' (x + e)) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        ContDiffWithinAt.comp (((y + δ) + v)) hgp hfp (fun x hx => ⟨x, hx, rfl⟩)
      have h2 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x => (1 / 2 : ℝ) * u' (x + (-e))) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) := by
        simpa [smul_eq_mul] using ContDiffWithinAt.const_smul (1 / 2 : ℝ) hcompm
      have h3 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x => (1 / 2 : ℝ) * u' (x + e)) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) := by
        simpa [smul_eq_mul] using ContDiffWithinAt.const_smul (1 / 2 : ℝ) hcompp
      have hA1 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x : Fin d → ℝ => u' x - (1 / 2) * u' (x + (-e))) (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        hreg0.sub h2
      have hcomb : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞)
          (fun x : Fin d → ℝ => u' x - (1 / 2) * u' (x + (-e)) - (1 / 2) * u' (x + e))
          (Statlib.Imported.IntermediateMixed.unitCube d) ((y + δ) + v) :=
        hA1.sub h3
      have hgoal : Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: L') u
          = fun x => u' x - (1 / 2) * u' (x + (-e)) - (1 / 2) * u' (x + e) := by
        funext x
        simp [Statlib.Imported.IntermediateMixed.iterHolderDelta, Statlib.Imported.IntermediateMixed.holderDelta, u', e, sub_eq_add_neg]
      rw [hgoal]
      exact hcomb
  /- @proof-region region.target-node.session.55c8b70d0da00ddc end -/

end Statlib.Imported
end

