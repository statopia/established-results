import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_2731678451_1cc6629d : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2) (hd0 : n + 2 = Theta.dim 0) (hd1 : 2 * n + 4 = Theta.dim 1)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ) else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n)),
    ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2) := by
  /- @proof-region region.target-node.session.9b951ec7b8fc9d38 begin -/
  intro n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hW0 hb0
  let σ : Fin (2 * n + 4) → Fin (n + 2) := fun i =>
    if hh1 : i.val < n + 2 then ⟨i.val, hh1⟩
    else if hh2 : i.val < n + 4 then ⟨1, by omega⟩
    else ⟨i.val - (n + 2), by have hi := i.isLt; omega⟩
  let γ : Fin (2 * n + 4) → ℝ := fun i =>
    if i.val < n + 2 then 1 else if i.val = n + 2 then Ms else if i.val = n + 3 then -Ms else -Ms
  have hrow : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) = if q = σ i then γ i else 0 := by
    intro i q
    simpa only [σ, γ] using hW0 i q
  apply Real.sSup_le _ (Real.sqrt_nonneg _)
  rintro d ⟨I, J, hI, hJ, rfl⟩
  have hJu : J = Finset.univ := by simpa [admSet] using hJ
  rw [hJu]
  have hIadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Theta 0 i ≠ -(rowPair Theta 0 j) := by
    simpa [admSet, hdepth] using hI
  have hune : (Finset.univ : Finset (Fin (Theta.dim 0))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  unfold submatrixNorm
  by_cases hIn : I.Nonempty
  · rw [if_pos ⟨hIn, hune⟩]
    have hsum : ∀ v : ↥(Finset.univ : Finset (Fin (Theta.dim 0))) → ℝ,
        ∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 ↑i ↑j * v j) ^ 2
          ≤ (1 + Ms ^ 2) * ∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), (v j) ^ 2 := by
      intro v
      have hrt0 : ∀ a : Fin (Theta.dim 0), Fin.cast hd0 (Fin.cast hd0.symm a) = a :=
        fun a => Fin.ext (by simp)
      have hrt0' : ∀ a : Fin (n + 2), Fin.cast hd0.symm (Fin.cast hd0 a) = a :=
        fun a => Fin.ext (by simp)
      have hrt1 : ∀ a : Fin (Theta.dim 1), Fin.cast hd1 (Fin.cast hd1.symm a) = a :=
        fun a => Fin.ext (by simp)
      set W₀ : Fin (Theta.dim 0) → ℝ := fun j => v ⟨j, Finset.mem_univ j⟩ with hW₀
      have hcoe : ∀ f : (↥(Finset.univ : Finset (Fin (Theta.dim 0)))) → ℝ,
          (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), f j)
            = ∑ j : Fin (Theta.dim 0), f ⟨j, Finset.mem_univ j⟩ := by
        intro f
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (Finset.univ : Finset (Fin (Theta.dim 0)))
          (fun j => f ⟨j, Finset.mem_univ j⟩)
      have hentry : ∀ (i : ↥I) (j : Fin (Theta.dim 0)),
          Theta.weight 0 (↑i) j
            = if j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
                then γ (Fin.cast hd1.symm (↑i)) else 0 := by
        intro i j
        have h1 := hrow (Fin.cast hd1.symm (↑i)) (Fin.cast hd0.symm j)
        rw [hrt1 (↑i), hrt0 j] at h1
        rw [h1]
        have hiff : ((Fin.cast hd0.symm j) = σ (Fin.cast hd1.symm (↑i)))
            ↔ (j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) := by
          constructor
          · intro h; rw [← hrt0 j, h]
          · intro h; rw [h]; exact hrt0' _
        simp only [hiff]
      have hrowsum : ∀ i : ↥I,
          (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 (↑i) (↑j) * v j)
            = γ (Fin.cast hd1.symm (↑i)) * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) := by
        intro i
        rw [hcoe (fun j => Theta.weight 0 (↑i) (↑j) * v j)]
        have hstep : ∀ j : Fin (Theta.dim 0),
            Theta.weight 0 (↑i) j * v ⟨j, Finset.mem_univ j⟩
              = if j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
                  then γ (Fin.cast hd1.symm (↑i)) * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i))))
                  else 0 := by
          intro j
          rw [hentry i j]
          by_cases h : j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h, zero_mul]
        rw [Finset.sum_congr rfl (fun j _ => hstep j)]
        rw [Finset.sum_ite_eq']
        simp
      have hgoal1 : (∑ i : ↥I,
            (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 (↑i) (↑j) * v j) ^ 2)
          = ∑ i : ↥I,
              γ (Fin.cast hd1.symm (↑i)) ^ 2
                * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hrowsum i]; ring
      have hkval : ∀ i : ↥I, (Fin.cast hd1.symm (↑i) : Fin (2 * n + 4)).val = (↑i : Fin (Theta.dim 1)).val :=
        fun i => by simp
      have hc2 : Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
          = (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) := Fin.ext (by simp)
      have hc3 : Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
          = (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) := Fin.ext (by simp)
      have hσ2 : σ (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = ⟨1, by omega⟩ := by
        have e1 : ¬ ((⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
        have e2 : (⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 4 := by simp
        simp only [σ]
        rw [dif_neg e1, dif_pos e2]
      have hσ3 : σ (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = ⟨1, by omega⟩ := by
        have e1 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
        have e2 : (⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 4 := by simp
        simp only [σ]
        rw [dif_neg e1, dif_pos e2]
      have hγ2 : γ (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms := by
        simp only [γ]
        simp
      have hγ3 : γ (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
        simp only [γ]
        simp
      have hb2 : Theta.bias 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) = -(Ms * t) := by
        have e1 : ¬ ((⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
        have e2 : (⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val = n + 2 := by simp
        rw [← hc2, hb0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)), dif_neg e1, dif_pos e2]
      have hb3 : Theta.bias 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) = Ms * t := by
        have e1 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
        have e2 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val = n + 2) := by simp
        have e3 : (⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val = n + 3 := by simp
        rw [← hc3, hb0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)), dif_neg e1, dif_neg e2, dif_pos e3]
      have hw2 : ∀ q : Fin (Theta.dim 0),
          Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q
            = if Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2)) then Ms else 0 := by
        intro q
        have h1 := hrow (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) (Fin.cast hd0.symm q)
        rw [hc2, hrt0 q, hσ2, hγ2] at h1
        exact h1
      have hw3 : ∀ q : Fin (Theta.dim 0),
          Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q
            = if Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2)) then -Ms else 0 := by
        intro q
        have h1 := hrow (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) (Fin.cast hd0.symm q)
        rw [hc3, hrt0 q, hσ3, hγ3] at h1
        exact h1
      have hexcl : ¬ ((⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I
          ∧ (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I) := by
        rintro ⟨h2, h3⟩
        refine hIadm _ h2 _ h3 (by simp) ?_
        have hw : (fun q => Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q)
            = -(fun q => Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q) := by
          funext q
          change Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q
            = -Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q
          rw [hw2 q, hw3 q]
          by_cases hq : Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2))
          · rw [if_pos hq, if_pos hq]; ring
          · rw [if_neg hq, if_neg hq]; ring
        have hb : Theta.bias 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1))
            = -(Theta.bias 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1))) := by
          rw [hb2, hb3]
        simpa only [rowPair] using Prod.ext hw hb

      have hγL : ∀ i : ↥I, (↑i : Fin (Theta.dim 1)).val < n + 2 →
          γ (Fin.cast hd1.symm (↑i)) ^ 2 = 1 := by
        intro i hi
        simp only [γ]
        rw [hkval i, if_pos hi]
        ring
      have hγH : ∀ i : ↥I, ¬ (↑i : Fin (Theta.dim 1)).val < n + 2 →
          γ (Fin.cast hd1.symm (↑i)) ^ 2 = Ms ^ 2 := by
        intro i hi
        simp only [γ]
        rw [hkval i, if_neg hi]
        split_ifs <;> ring
      have hcolval : ∀ (kk : Fin (2 * n + 4)), kk.val < n + 2 → (σ kk).val = kk.val := by
        intro kk hkk
        simp only [σ]
        rw [dif_pos hkk]
      have hcolL : ∀ i : ↥I, (↑i : Fin (Theta.dim 1)).val < n + 2 →
          (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))).val = (↑i : Fin (Theta.dim 1)).val := by
        intro i hi
        have h1 : (σ (Fin.cast hd1.symm (↑i))).val = (↑i : Fin (Theta.dim 1)).val := by
          rw [hcolval (Fin.cast hd1.symm (↑i)) (by rw [hkval i]; exact hi), hkval i]
        simpa using h1
      have hcol4 : ∀ (kk : Fin (2 * n + 4)), ¬ kk.val < n + 2 →
          (σ kk).val = if kk.val < n + 4 then 1 else kk.val - (n + 2) := by
        intro kk hkk
        simp only [σ]
        rw [dif_neg hkk]
        by_cases h4 : kk.val < n + 4
        · rw [dif_pos h4, if_pos h4]
        · rw [dif_neg h4, if_neg h4]
      have hcolH : ∀ i : ↥I, ¬ (↑i : Fin (Theta.dim 1)).val < n + 2 →
          (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))).val
            = if (↑i : Fin (Theta.dim 1)).val < n + 4 then 1
              else (↑i : Fin (Theta.dim 1)).val - (n + 2) := by
        intro i hi
        have h1 : (σ (Fin.cast hd1.symm (↑i))).val
            = if (Fin.cast hd1.symm (↑i)).val < n + 4 then 1
              else (Fin.cast hd1.symm (↑i)).val - (n + 2) :=
          hcol4 _ (by rw [hkval i]; exact hi)
        rw [hkval i] at h1
        simpa using h1
      have hInjL : ∀ a ∈ (Finset.univ.filter (fun i : ↥I => (↑i : Fin (Theta.dim 1)).val < n + 2)),
          ∀ b ∈ (Finset.univ.filter (fun i : ↥I => (↑i : Fin (Theta.dim 1)).val < n + 2)),
          Fin.cast hd0 (σ (Fin.cast hd1.symm (↑a))) = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑b))) →
            a = b := by
        intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := hcolL a ha
        have h2 := hcolL b hb
        rw [hab] at h1
        rw [h1] at h2
        exact Subtype.ext (Fin.ext h2)
      have hInjH : ∀ a ∈ (Finset.univ.filter (fun i : ↥I => ¬ (↑i : Fin (Theta.dim 1)).val < n + 2)),
          ∀ b ∈ (Finset.univ.filter (fun i : ↥I => ¬ (↑i : Fin (Theta.dim 1)).val < n + 2)),
          Fin.cast hd0 (σ (Fin.cast hd1.symm (↑a))) = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑b))) →
            a = b := by
        intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := hcolH a ha
        have h2 := hcolH b hb
        rw [hab] at h1
        have hsa := (a : Fin (Theta.dim 1)).isLt
        have hsb := (b : Fin (Theta.dim 1)).isLt
        by_cases h4a : (↑a : Fin (Theta.dim 1)).val < n + 4
        · by_cases h4b : (↑b : Fin (Theta.dim 1)).val < n + 4
          · have ea : (↑a : Fin (Theta.dim 1)).val = n + 2 ∨ (↑a : Fin (Theta.dim 1)).val = n + 3 := by
              omega
            have eb : (↑b : Fin (Theta.dim 1)).val = n + 2 ∨ (↑b : Fin (Theta.dim 1)).val = n + 3 := by
              omega
            rcases ea with ea | ea <;> rcases eb with eb | eb
            · exact Subtype.ext (Fin.ext (by omega))
            · exfalso
              have m2 : (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                have e : (↑a : Fin (Theta.dim 1)) = ⟨n + 2, by omega⟩ := Fin.ext (by omega)
                rw [← e]; exact a.property
              have m3 : (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                have e : (↑b : Fin (Theta.dim 1)) = ⟨n + 3, by omega⟩ := Fin.ext (by omega)
                rw [← e]; exact b.property
              exact hexcl ⟨m2, m3⟩
            · exfalso
              have m2 : (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                have e : (↑b : Fin (Theta.dim 1)) = ⟨n + 2, by omega⟩ := Fin.ext (by omega)
                rw [← e]; exact b.property
              have m3 : (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                have e : (↑a : Fin (Theta.dim 1)) = ⟨n + 3, by omega⟩ := Fin.ext (by omega)
                rw [← e]; exact a.property
              exact hexcl ⟨m2, m3⟩
            · exact Subtype.ext (Fin.ext (by omega))
          · rw [if_pos h4a] at h1
            rw [if_neg h4b] at h2
            rw [h1] at h2
            omega
        · by_cases h4b : (↑b : Fin (Theta.dim 1)).val < n + 4
          · rw [if_neg h4a] at h1
            rw [if_pos h4b] at h2
            rw [h1] at h2
            omega
          · rw [if_neg h4a] at h1
            rw [if_neg h4b] at h2
            rw [h1] at h2
            exact Subtype.ext (Fin.ext (by omega))
      have hsplit : (∑ i : ↥I,
              γ (Fin.cast hd1.symm (↑i)) ^ 2
                * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
          = (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
            + (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hp : (↑i : Fin (Theta.dim 1)).val < n + 2
        · rw [if_pos hp, if_pos hp, hγL i hp]
          ring
        · rw [if_neg hp, if_neg hp, hγH i hp]
          ring
      have hlow : (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
          ≤ ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by
        rw [← Finset.sum_filter]
        rw [← Finset.sum_image (f := fun j : Fin (Theta.dim 0) => W₀ j ^ 2) hInjL]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg (W₀ j))
      have hhigh : (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
          ≤ Ms ^ 2 * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by
        have hswap : ∀ i : ↥I, (if (↑i : Fin (Theta.dim 1)).val < n + 2 then (0 : ℝ)
              else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
            = if ¬ ((↑i : Fin (Theta.dim 1)).val < n + 2)
              then Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0 := by
          intro i
          by_cases h : (↑i : Fin (Theta.dim 1)).val < n + 2
          · rw [if_pos h, if_neg (fun hn => hn h)]
          · rw [if_neg h, if_pos h]
        rw [Finset.sum_congr rfl (fun i _ => hswap i)]
        rw [← Finset.sum_filter (s := (Finset.univ : Finset ↥I))
          (p := fun i : ↥I => ¬ ((↑i : Fin (Theta.dim 1)).val < n + 2))
          (f := fun i : ↥I => Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Ms)
        rw [← Finset.sum_image (f := fun j : Fin (Theta.dim 0) => W₀ j ^ 2) hInjH]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg (W₀ j))
      rw [hgoal1, hcoe (fun j => (v j) ^ 2)]
      rw [hsplit]
      calc (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
            + (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
          ≤ (∑ j : Fin (Theta.dim 0), W₀ j ^ 2) + Ms ^ 2 * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 :=
            add_le_add hlow hhigh
        _ = (1 + Ms ^ 2) * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by ring
    have hS : ∀ x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin (Theta.dim 0))),
        ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥(Finset.univ : Finset (Fin (Theta.dim 0)))) => Theta.weight 0 ↑i ↑j)) x‖
          ≤ Real.sqrt (1 + Ms ^ 2) * ‖x‖ := by
      intro x
      set A : Matrix ↥I ↥(Finset.univ : Finset (Fin (Theta.dim 0))) ℝ :=
        fun i j => Theta.weight 0 ↑i ↑j with hA
      have hsq : ∀ r : ℝ, ‖r‖ ^ 2 = r ^ 2 := fun r => by
        rw [Real.norm_eq_abs, pow_two, pow_two, abs_mul_abs_self]
      have hnormx : ‖x‖ ^ 2 = ∑ j, (x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl (fun j _ => hsq (x.ofLp j))
      have hnormAx : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = ∑ i : ↥I, (∑ j, A i j * x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.ofLp_toEuclideanLin_apply]
        exact hsq _
      have hbnd : ∑ i : ↥I, (∑ j, A i j * x.ofLp j) ^ 2 ≤ (1 + Ms ^ 2) * ∑ j, (x.ofLp j) ^ 2 := by
        simpa only [hA] using hsum x.ofLp
      have hkeysq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (1 + Ms ^ 2) * ‖x‖ ^ 2 := by
        rw [hnormAx, hnormx]
        exact hbnd
      calc ‖(Matrix.toEuclideanLin A) x‖
          = Real.sqrt (‖(Matrix.toEuclideanLin A) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 + Ms ^ 2) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hkeysq
        _ = Real.sqrt (1 + Ms ^ 2) * Real.sqrt (‖x‖ ^ 2) := by
              rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + Ms ^ 2)]
        _ = Real.sqrt (1 + Ms ^ 2) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    unfold matOpNorm
    apply ContinuousLinearMap.opNorm_le_bound
    · positivity
    · intro x
      simp only [LinearMap.coe_toContinuousLinearMap']
      exact hS x
  · rw [if_neg (fun h => hIn h.1)]
    exact Real.sqrt_nonneg _
  /- @proof-region region.target-node.session.9b951ec7b8fc9d38 end -/

end
end Statlib.Imported

