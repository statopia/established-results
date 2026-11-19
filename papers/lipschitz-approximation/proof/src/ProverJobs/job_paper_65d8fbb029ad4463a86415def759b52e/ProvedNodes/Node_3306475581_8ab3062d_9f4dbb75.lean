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
theorem statopia_math_node_3306475581_8ab3062d : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (n : ℕ) (V : Fin n → Fin d)
    (u : (Fin d → ℝ) → ℝ) (a : Fin d) (z : Fin d → ℝ)
    (hconv : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d))
    (hz : z ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hu0 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d) z)
    (hum : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d)
      (z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))
    (hup : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d)
      (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))
    (hint_m_lo : 0 < (z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a)
    (hint_m_hi : (z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a < 1)
    (hint_p_lo : 0 < (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a)
    (hint_p_hi : (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a < 1),
    (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.holderDelta h a u) (Statlib.Imported.IntermediateMixed.unitCube d) z)
        (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
      = Statlib.Imported.IntermediateMixed.holderDelta h a
          (fun w : Fin d → ℝ =>
            (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) w)
              (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) z := by
  /- @proof-region region.target-node.session.76ade04abb8e82bb begin -/
  intro d hd h n V u a z hconv hz hu0 hum hup hint_m_lo hint_m_hi hint_p_lo hint_p_hi
  let c : Fin d → ℝ := (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)
  have hc : c = (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ) := rfl
  have hadd_ap : ∀ (w v : Fin d → ℝ) (j : Fin d), (w + v) j = w j + v j := by
    intro w v j; simp
  have hsub_ap : ∀ (w v : Fin d → ℝ) (j : Fin d), (w - v) j = w j - v j := by
    intro w v j; simp
  have hneg_ap : ∀ (w : Fin d → ℝ) (j : Fin d), (-w) j = -w j := by
    intro w j; simp
  have hca : c a = h a / 2 := by simp [hc]
  have hc0 : ∀ j : Fin d, j ≠ a → c j = 0 := by
    intro j hj; simp [hc, hj]
  have hnc0 : ∀ j : Fin d, j ≠ a → (-c) j = 0 := by
    intro j hj
    have h := hc0 j hj
    simp [h]
  have hm_lo : 0 < (z - c) a := by rw [hc]; exact hint_m_lo
  have hm_hi : (z - c) a < 1 := by rw [hc]; exact hint_m_hi
  have hp_lo : 0 < (z + c) a := by rw [hc]; exact hint_p_lo
  have hp_hi : (z + c) a < 1 := by rw [hc]; exact hint_p_hi
  have hzlo : 0 < z a := by
    have h1 : 0 < z a - c a := by rw [← hsub_ap z c a]; exact hm_lo
    have h2 : 0 < z a + c a := by rw [← hadd_ap z c a]; exact hp_lo
    linarith
  have hzhi : z a < 1 := by
    have h1 : z a - c a < 1 := by rw [← hsub_ap z c a]; exact hm_hi
    have h2 : z a + c a < 1 := by rw [← hadd_ap z c a]; exact hp_hi
    linarith
  have hcube : ∀ w : Fin d → ℝ, (w ∈ Statlib.Imported.IntermediateMixed.unitCube d) ↔ ∀ j : Fin d, 0 ≤ w j ∧ w j ≤ 1 := by
    intro w
    have h1 : (w ∈ Statlib.Imported.IntermediateMixed.unitCube d) ↔ ((0 : Fin d → ℝ) ≤ w ∧ w ≤ 1) := by
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
    rw [h1]
    exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
  have hmem_img : ∀ (ε w : Fin d → ℝ),
      (w ∈ ((fun y : Fin d → ℝ => ε + y) '' Statlib.Imported.IntermediateMixed.unitCube d)) ↔
        ∀ j : Fin d, ε j ≤ w j ∧ w j ≤ ε j + 1 := by
    intro ε w
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro j
      have hyj := (hcube y).mp hy j
      change ε j ≤ (ε + y) j ∧ (ε + y) j ≤ ε j + 1
      rw [hadd_ap ε y j]
      exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
    · intro h
      refine ⟨w - ε, ?_, ?_⟩
      · rw [hcube]
        intro j
        rw [hsub_ap w ε j]
        exact ⟨by linarith [(h j).1], by linarith [(h j).2]⟩
      · funext j
        change (ε + (w - ε)) j = w j
        rw [hadd_ap ε (w - ε) j, hsub_ap w ε j]
        ring
  have hgeom : ∀ (ε x : Fin d → ℝ), (∀ j : Fin d, j ≠ a → ε j = 0) →
      ε a < x a → x a < ε a + 1 → 0 < x a → x a < 1 →
      Statlib.Imported.IntermediateMixed.unitCube d =ᶠ[nhds x] ((fun y : Fin d → ℝ => ε + y) '' Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro ε x hε hεa hεa' hx0 hx1
    have hopen : IsOpen {w : Fin d → ℝ | w a ∈ Set.Ioo (max 0 (ε a)) (min 1 (ε a + 1))} :=
      isOpen_Ioo.preimage (continuous_apply a)
    have hxmem : x a ∈ Set.Ioo (max 0 (ε a)) (min 1 (ε a + 1)) :=
      ⟨max_lt hx0 hεa, lt_min hx1 hεa'⟩
    have hev : ∀ᶠ w in nhds x, w a ∈ Set.Ioo (max 0 (ε a)) (min 1 (ε a + 1)) :=
      hopen.mem_nhds hxmem
    have hiff : ∀ w : Fin d → ℝ, w a ∈ Set.Ioo (max 0 (ε a)) (min 1 (ε a + 1)) →
        (w ∈ Statlib.Imported.IntermediateMixed.unitCube d ↔ w ∈ ((fun y : Fin d → ℝ => ε + y) '' Statlib.Imported.IntermediateMixed.unitCube d)) := by
      intro w hw
      have hwε : ε a < w a := lt_of_le_of_lt (le_max_right _ _) hw.1
      have hwε' : w a < ε a + 1 := lt_of_lt_of_le hw.2 (min_le_right _ _)
      have hw0 : 0 < w a := lt_of_le_of_lt (le_max_left _ _) hw.1
      have hw1 : w a < 1 := lt_of_lt_of_le hw.2 (min_le_left _ _)
      constructor
      · intro hwmem
        rw [hmem_img]
        intro j
        by_cases hj : j = a
        · subst hj
          exact ⟨le_of_lt hwε, le_of_lt hwε'⟩
        · have hεj : ε j = 0 := hε j hj
          have h := ((hcube w).mp hwmem) j
          simpa [hεj] using h
      · intro hwmem
        rw [hcube]
        intro j
        by_cases hj : j = a
        · rw [hj]
          exact ⟨le_of_lt hw0, le_of_lt hw1⟩
        · have hεj : ε j = 0 := hε j hj
          have h := (hmem_img ε w).mp hwmem j
          simpa [hεj] using h
    exact hev.mono (fun w hw => propext (hiff w hw))
  have hgeo_m : Statlib.Imported.IntermediateMixed.unitCube d =ᶠ[nhds (z - c)] ((fun y : Fin d → ℝ => -c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) :=
    hgeom (-c) (z - c) hnc0
      (by rw [hneg_ap c a, hsub_ap z c a]; linarith)
      (by rw [hneg_ap c a, hsub_ap z c a]; linarith) hm_lo hm_hi
  have hgeo_p : Statlib.Imported.IntermediateMixed.unitCube d =ᶠ[nhds (z + c)] ((fun y : Fin d → ℝ => c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) :=
    hgeom c (z + c) hc0
      (by rw [hadd_ap z c a]; linarith)
      (by rw [hadd_ap z c a]; linarith) hp_lo hp_hi
  have hid_sub : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => x - c) (Statlib.Imported.IntermediateMixed.unitCube d) z := by
    simpa using (contDiffWithinAt_id.sub contDiffWithinAt_const)
  have hid_add : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => x + c) (Statlib.Imported.IntermediateMixed.unitCube d) z := by
    simpa using (contDiffWithinAt_id.add contDiffWithinAt_const)
  have hmap_sub : Set.MapsTo (fun x : Fin d → ℝ => x - c) (Statlib.Imported.IntermediateMixed.unitCube d)
      ((fun y : Fin d → ℝ => -c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro x hx
    show (x - c) ∈ ((fun y : Fin d → ℝ => -c + y) '' Statlib.Imported.IntermediateMixed.unitCube d)
    rw [hmem_img]
    intro j
    have h := ((hcube x).mp hx) j
    by_cases hj : j = a
    · rw [hj] at h
      rw [hj]
      rw [hneg_ap c a, hsub_ap x c a]
      constructor <;> linarith [h.1, h.2]
    · have hcj : c j = 0 := hc0 j hj
      have hej : (-c) j = 0 := hnc0 j hj
      have hxj : (x - c) j = x j - c j := hsub_ap x c j
      simpa [hej, hxj, hcj] using h
  have hmap_add : Set.MapsTo (fun x : Fin d → ℝ => x + c) (Statlib.Imported.IntermediateMixed.unitCube d)
      ((fun y : Fin d → ℝ => c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro x hx
    show (x + c) ∈ ((fun y : Fin d → ℝ => c + y) '' Statlib.Imported.IntermediateMixed.unitCube d)
    rw [hmem_img]
    intro j
    have h := ((hcube x).mp hx) j
    by_cases hj : j = a
    · rw [hj] at h
      rw [hj]
      rw [hadd_ap x c a]
      constructor <;> linarith [h.1, h.2]
    · have hcj : c j = 0 := hc0 j hj
      have hxj : (x + c) j = x j + c j := hadd_ap x c j
      simpa [hcj, hxj] using h
  have hum' : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c) := by
    rw [hc]; exact hum
  have hup' : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c) := by
    rw [hc]; exact hup
  have hkey1 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u
      ((fun y : Fin d → ℝ => -c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) (z - c) :=
    hum'.congr_set hgeo_m
  have hkey2 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) u
      ((fun y : Fin d → ℝ => c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) (z + c) :=
    hup'.congr_set hgeo_p
  have hF1 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun x => u (x - c)) (Statlib.Imported.IntermediateMixed.unitCube d) z := by
    have h := ContDiffWithinAt.comp (f := fun x : Fin d → ℝ => x - c) z hkey1 hid_sub hmap_sub
    simpa using h
  have hF2 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun x => u (x + c)) (Statlib.Imported.IntermediateMixed.unitCube d) z := by
    have h := ContDiffWithinAt.comp (f := fun x : Fin d → ℝ => x + c) z hkey2 hid_add hmap_add
    simpa using h
  have hA3 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) ((-(1 / 2) : ℝ) • (fun x => u (x - c))) (Statlib.Imported.IntermediateMixed.unitCube d) z :=
    hF1.const_smul ((-(1 / 2) : ℝ))
  have hA4 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) ((-(1 / 2) : ℝ) • (fun x => u (x + c))) (Statlib.Imported.IntermediateMixed.unitCube d) z :=
    hF2.const_smul ((-(1 / 2) : ℝ))
  have hA5 : ContDiffWithinAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (u + (-(1 / 2) : ℝ) • (fun x => u (x - c))) (Statlib.Imported.IntermediateMixed.unitCube d) z :=
    hu0.add hA3
  have hhalf : ∀ y : ℝ, -((1 / 2) * y) = (-(1 / 2) : ℝ) • y := by
    intro y
    rw [smul_eq_mul]
    ring
  have hfun : Statlib.Imported.IntermediateMixed.holderDelta h a u
      = u + (-(1 / 2) : ℝ) • (fun x => u (x - c)) + (-(1 / 2) : ℝ) • (fun x => u (x + c)) := by
    have h1 : (-(1 / 2) : ℝ) • (fun x : Fin d → ℝ => u (x - c)) = fun x => (-(1 / 2) : ℝ) * u (x - c) := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
    have h2 : (-(1 / 2) : ℝ) • (fun x : Fin d → ℝ => u (x + c)) = fun x => (-(1 / 2) : ℝ) * u (x + c) := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]
    funext x
    simp only [Statlib.Imported.IntermediateMixed.holderDelta, ← hc, sub_eq_add_neg, Pi.add_apply, neg_mul]
  have step1 : iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.holderDelta h a u) (Statlib.Imported.IntermediateMixed.unitCube d) z
      = iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) z
        + (-(1 / 2) : ℝ) • iteratedFDerivWithin ℝ n (fun x => u (x - c)) (Statlib.Imported.IntermediateMixed.unitCube d) z
        + (-(1 / 2) : ℝ) • iteratedFDerivWithin ℝ n (fun x => u (x + c)) (Statlib.Imported.IntermediateMixed.unitCube d) z := by
    rw [hfun,
      iteratedFDerivWithin_add_apply hA5 hA4 hconv hz,
      iteratedFDerivWithin_add_apply hu0 hA3 hconv hz,
      iteratedFDerivWithin_const_smul_apply hF1 hconv hz,
      iteratedFDerivWithin_const_smul_apply hF2 hconv hz]
  have hkey_m : iteratedFDerivWithin ℝ n (fun x => u (x - c)) (Statlib.Imported.IntermediateMixed.unitCube d) z
      = iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c) := by
    rw [iteratedFDerivWithin_comp_sub (𝕜 := ℝ) (f := u) n c]
    change iteratedFDerivWithin ℝ n u ((fun y : Fin d → ℝ => -c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) (z - c)
      = iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c)
    rw [iteratedFDerivWithin_congr_set (f := u) (x := z - c) hgeo_m.symm n]
  have hkey_p : iteratedFDerivWithin ℝ n (fun x => u (x + c)) (Statlib.Imported.IntermediateMixed.unitCube d) z
      = iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c) := by
    rw [iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := u) n c z]
    change iteratedFDerivWithin ℝ n u ((fun y : Fin d → ℝ => c + y) '' Statlib.Imported.IntermediateMixed.unitCube d) (z + c)
      = iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c)
    rw [iteratedFDerivWithin_congr_set (f := u) (x := z + c) hgeo_p.symm n]
  have step2 : (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.holderDelta h a u) (Statlib.Imported.IntermediateMixed.unitCube d) z)
        (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
      = (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) z) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
        + (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
        + (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) := by
    rw [step1, hkey_m, hkey_p]
    simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply]
  have hRHS : Statlib.Imported.IntermediateMixed.holderDelta h a
        (fun w : Fin d → ℝ =>
          (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) w) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) z
      = (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) z) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
        + (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
        + (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) := by
    have e1 : (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
        = -((1 / 2) * ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z - c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))) :=
      (hhalf _).symm
    have e2 : (-(1 / 2) : ℝ) • ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
        = -((1 / 2) * ((iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) (z + c)) (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))) :=
      (hhalf _).symm
    rw [e1, e2]
    simp only [Statlib.Imported.IntermediateMixed.holderDelta, ← hc, sub_eq_add_neg]
  rw [step2, hRHS]
  /- @proof-region region.target-node.session.76ade04abb8e82bb end -/

end Statlib.Imported
end

