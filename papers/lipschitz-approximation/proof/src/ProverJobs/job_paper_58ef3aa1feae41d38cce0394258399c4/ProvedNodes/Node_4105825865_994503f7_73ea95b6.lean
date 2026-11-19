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
theorem statopia_math_node_4105825865_994503f7 : ∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (levK ℓ k)),
    
    (∀ x : ℝ, mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
        - max (nodeCoord ℓ k a DiffSign.zero - x) 0
        = mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|) ∧
    
    (∀ x : ℝ, tent ℓ k a x
        = max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|)) ∧
    (∀ x : ℝ, nodeCoord ℓ k a DiffSign.neg ≤ x → x ≤ nodeCoord ℓ k a DiffSign.pos →
        tent ℓ k a x
          = mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
              - max (nodeCoord ℓ k a DiffSign.zero - x) 0) ∧
    (∀ x : ℝ, x ∉ Set.Icc (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
        tent ℓ k a x = 0) ∧
    (∀ x : ℝ, x ∉ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
        mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
            - max (nodeCoord ℓ k a DiffSign.zero - x) 0 ≤ 0) ∧
    
    (∀ x : ℝ, 0 ≤ tent ℓ k a x) ∧
    (tent ℓ k a (nodeCoord ℓ k a DiffSign.zero) = mesh ℓ k / 2) ∧
    ({x : ℝ | tent ℓ k a x > 0}
        = Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos)) ∧
    
    Continuous (fun x : ℝ => tent ℓ k a x) ∧
    
    (∀ x : ℝ, ∀ b b' : Fin (levK ℓ k), tent ℓ k b x > 0 → tent ℓ k b' x > 0 → b = b') ∧
    (∀ b b' : Fin (levK ℓ k), b ≠ b' → (b : ℕ) % 2 = (b' : ℕ) % 2 →
        Disjoint (Set.Ioo (((b : ℕ) : ℝ) * mesh ℓ k) ((((b : ℕ) : ℝ) + 1) * mesh ℓ k))
          (Set.Ioo (((b' : ℕ) : ℝ) * mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * mesh ℓ k))) := by
  /- @proof-region region.target-node.session.4954a3889ef3fb44 begin -/
  intro d hd ℓ k a
  have hpos : (0:ℝ) < mesh ℓ k := by
    unfold mesh
    rw [inv_pos]
    have h1 : (0:ℕ) < levK ℓ k := by
      unfold levK
      exact pow_pos (by norm_num) (ℓ k)
    exact_mod_cast h1
  have hz1 : nodeCoord ℓ k a DiffSign.zero - mesh ℓ k / 2 = nodeCoord ℓ k a DiffSign.neg := by
    simp only [nodeCoord]; ring
  have hz2 : nodeCoord ℓ k a DiffSign.zero + mesh ℓ k / 2 = nodeCoord ℓ k a DiffSign.pos := by
    simp only [nodeCoord]; ring
  have habs_max : ∀ y : ℝ, max y 0 + max (-y) 0 = |y| := by
    intro y
    by_cases hy : (0:ℝ) ≤ y
    · rw [max_eq_left hy, max_eq_right (by linarith : -y ≤ 0), abs_of_nonneg hy]; ring
    · have hy' : y < 0 := not_le.mp hy
      rw [max_eq_right (le_of_lt hy'), max_eq_left (by linarith : (0:ℝ) ≤ -y), abs_of_neg hy']; ring
  have hpart1 : ∀ x : ℝ, mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
      - max (nodeCoord ℓ k a DiffSign.zero - x) 0
      = mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero| := by
    intro x
    have h := habs_max (x - nodeCoord ℓ k a DiffSign.zero)
    have hneg : -(x - nodeCoord ℓ k a DiffSign.zero) = nodeCoord ℓ k a DiffSign.zero - x := by ring
    rw [hneg] at h
    linarith
  have htent : ∀ c : Fin (levK ℓ k), ∀ x : ℝ,
      tent ℓ k c x = max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k c DiffSign.zero|) := by
    intro c x
    unfold tent
    simp only [nodeCoord]
    have hz : ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - ((c:ℕ):ℝ) * mesh ℓ k = mesh ℓ k / 2 := by ring
    have hp : ((((c:ℕ):ℝ) + 1) * mesh ℓ k) - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) = mesh ℓ k / 2 := by ring
    by_cases h1 : x ∈ Set.Icc (((c:ℕ):ℝ) * mesh ℓ k) ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)
    · rw [if_pos h1]
      obtain ⟨hx1, hx2⟩ := h1
      have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - x := by
        rw [abs_of_nonpos (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ≤ 0)]; ring
      rw [habs, max_eq_right (by linarith [hz] : (0:ℝ) ≤ mesh ℓ k / 2 - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k - x))]
      linarith [hz]
    · by_cases h2 : x ∈ Set.Icc ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ((((c:ℕ):ℝ) + 1) * mesh ℓ k)
      · rw [if_neg h1, if_pos h2]
        obtain ⟨hx1, hx2⟩ := h2
        have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k))]
        rw [habs, max_eq_right (by linarith [hp] : (0:ℝ) ≤ mesh ℓ k / 2 - (x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)))]
        linarith [hp]
      · rw [if_neg h1, if_neg h2]
        have h1' : x < ((c:ℕ):ℝ) * mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) < x := by
          simpa only [Set.mem_Icc, not_and_or, not_le] using h1
        have h2' : x < ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ∨ ((((c:ℕ):ℝ) + 1) * mesh ℓ k) < x := by
          simpa only [Set.mem_Icc, not_and_or, not_le] using h2
        have hoff : x < ((c:ℕ):ℝ) * mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1) * mesh ℓ k) < x := by
          rcases h1' with hh | hh
          · exact Or.inl hh
          · rcases h2' with hh2 | hh2
            · exact absurd hh2 (by linarith)
            · exact Or.inr hh2
        have hle : mesh ℓ k / 2 - |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| ≤ 0 := by
          rcases hoff with hlt | hgt
          · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - x := by
              rw [abs_of_neg (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) < 0)]; ring
            rw [habs]; linarith [hz]
          · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) := by
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k))]
            rw [habs]; linarith [hp]
        rw [max_eq_left hle]
  have hsupp : ∀ c : Fin (levK ℓ k), ∀ x : ℝ, tent ℓ k c x > 0 →
      x ∈ Set.Ioo (nodeCoord ℓ k c DiffSign.neg) (nodeCoord ℓ k c DiffSign.pos) := by
    intro c x hx
    have hx0 : (0:ℝ) < tent ℓ k c x := hx
    rw [htent c x, lt_max_iff] at hx0
    rcases hx0 with h | h
    · linarith
    · rw [sub_pos, abs_lt] at h
      obtain ⟨h1, h2⟩ := h
      have e1 : nodeCoord ℓ k c DiffSign.zero - mesh ℓ k / 2 = nodeCoord ℓ k c DiffSign.neg := by
        simp only [nodeCoord]; ring
      have e2 : nodeCoord ℓ k c DiffSign.zero + mesh ℓ k / 2 = nodeCoord ℓ k c DiffSign.pos := by
        simp only [nodeCoord]; ring
      rw [Set.mem_Ioo]
      constructor <;> linarith
  have hdisj : ∀ b b' : Fin (levK ℓ k), b ≠ b' →
      Disjoint (Set.Ioo (((b:ℕ):ℝ) * mesh ℓ k) ((((b:ℕ):ℝ) + 1) * mesh ℓ k))
        (Set.Ioo (((b':ℕ):ℝ) * mesh ℓ k) ((((b':ℕ):ℝ) + 1) * mesh ℓ k)) := by
    intro b b' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Ioo] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx1', hx2'⟩ := hx'
    have hne' : (b:ℕ) ≠ (b':ℕ) := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hcast : ((b:ℕ):ℝ) + 1 ≤ ((b':ℕ):ℝ) := by
        have h1 : (b:ℕ) + 1 ≤ (b':ℕ) := Nat.succ_le_of_lt hlt
        exact_mod_cast h1
      have hle : (((b:ℕ):ℝ) + 1) * mesh ℓ k ≤ ((b':ℕ):ℝ) * mesh ℓ k :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
      linarith
    · have hcast : ((b':ℕ):ℝ) + 1 ≤ ((b:ℕ):ℝ) := by
        have h1 : (b':ℕ) + 1 ≤ (b:ℕ) := Nat.succ_le_of_lt hlt
        exact_mod_cast h1
      have hle : (((b':ℕ):ℝ) + 1) * mesh ℓ k ≤ ((b:ℕ):ℝ) * mesh ℓ k :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
      linarith
  have hpart3 : ∀ x : ℝ, nodeCoord ℓ k a DiffSign.neg ≤ x → x ≤ nodeCoord ℓ k a DiffSign.pos →
      tent ℓ k a x = mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0 - max (nodeCoord ℓ k a DiffSign.zero - x) 0 := by
    intro x hx1 hx2
    rw [htent a x, hpart1 x]
    have habs : |x - nodeCoord ℓ k a DiffSign.zero| ≤ mesh ℓ k / 2 := by
      rw [abs_le]
      constructor
      · linarith [hz1]
      · linarith [hz2]
    rw [max_eq_right (by linarith : (0:ℝ) ≤ mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|)]
  have hpart4 : ∀ x : ℝ, x ∉ Set.Icc (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
      tent ℓ k a x = 0 := by
    intro x hx
    rw [htent a x]
    have hmem : x < nodeCoord ℓ k a DiffSign.neg ∨ nodeCoord ℓ k a DiffSign.pos < x := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hx
    have hle : mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero| ≤ 0 := by
      rcases hmem with h | h
      · have habs : |x - nodeCoord ℓ k a DiffSign.zero| = nodeCoord ℓ k a DiffSign.zero - x := by
          rw [abs_of_nonpos (by linarith [hz1] : x - nodeCoord ℓ k a DiffSign.zero ≤ 0)]; ring
        rw [habs]; linarith [hz1]
      · have habs : |x - nodeCoord ℓ k a DiffSign.zero| = x - nodeCoord ℓ k a DiffSign.zero := by
          rw [abs_of_nonneg (by linarith [hz2] : (0:ℝ) ≤ x - nodeCoord ℓ k a DiffSign.zero)]
        rw [habs]; linarith [hz2]
    rw [max_eq_left hle]
  have hpart5 : ∀ x : ℝ, x ∉ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
      mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0 - max (nodeCoord ℓ k a DiffSign.zero - x) 0 ≤ 0 := by
    intro x hx
    rw [hpart1 x]
    have hmem : x ≤ nodeCoord ℓ k a DiffSign.neg ∨ nodeCoord ℓ k a DiffSign.pos ≤ x := by
      simpa only [Set.mem_Ioo, not_and_or, not_lt] using hx
    rcases hmem with h | h
    · have habs : |x - nodeCoord ℓ k a DiffSign.zero| = nodeCoord ℓ k a DiffSign.zero - x := by
        rw [abs_of_nonpos (by linarith [hz1] : x - nodeCoord ℓ k a DiffSign.zero ≤ 0)]; ring
      rw [habs]; linarith [hz1]
    · have habs : |x - nodeCoord ℓ k a DiffSign.zero| = x - nodeCoord ℓ k a DiffSign.zero := by
        rw [abs_of_nonneg (by linarith [hz2] : (0:ℝ) ≤ x - nodeCoord ℓ k a DiffSign.zero)]
      rw [habs]; linarith [hz2]
  have hpart6 : ∀ x : ℝ, 0 ≤ tent ℓ k a x := by
    intro x
    rw [htent a x]
    exact le_max_left _ _
  have hpart7 : tent ℓ k a (nodeCoord ℓ k a DiffSign.zero) = mesh ℓ k / 2 := by
    rw [htent a (nodeCoord ℓ k a DiffSign.zero)]
    rw [sub_self, abs_zero, sub_zero]
    rw [max_eq_right (by linarith : (0:ℝ) ≤ mesh ℓ k / 2)]
  have hpart8 : {x : ℝ | tent ℓ k a x > 0} = Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [htent a x]
    change (0:ℝ) < max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|) ↔ x ∈ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos)
    rw [show (0:ℝ) < max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|) ↔ 0 < mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero| by
      rw [lt_max_iff]; simp]
    rw [sub_pos, abs_lt, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith [hz1], by linarith [hz2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith [hz1], by linarith [hz2]⟩
  have hpart9 : Continuous (fun x : ℝ => tent ℓ k a x) := by
    have heq : (fun x : ℝ => tent ℓ k a x) = (fun x : ℝ => max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|)) := funext (fun x => htent a x)
    rw [heq]
    have h1 : Continuous (fun x : ℝ => mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|) :=
      continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))
    exact continuous_const.max h1
  have hpart10 : ∀ x : ℝ, ∀ b b' : Fin (levK ℓ k), tent ℓ k b x > 0 → tent ℓ k b' x > 0 → b = b' := by
    intro x b b' hb hb'
    by_cases heq : b = b'
    · exact heq
    · exfalso
      have hb1 := hsupp b x hb
      have hb2 := hsupp b' x hb'
      simp only [nodeCoord] at hb1 hb2
      exact Set.disjoint_left.mp (hdisj b b' heq) hb1 hb2
  have hpart11 : ∀ b b' : Fin (levK ℓ k), b ≠ b' → (b:ℕ) % 2 = (b':ℕ) % 2 →
      Disjoint (Set.Ioo (((b:ℕ):ℝ) * mesh ℓ k) ((((b:ℕ):ℝ) + 1) * mesh ℓ k))
        (Set.Ioo (((b':ℕ):ℝ) * mesh ℓ k) ((((b':ℕ):ℝ) + 1) * mesh ℓ k)) := by
    intro b b' hne _
    exact hdisj b b' hne
  exact ⟨hpart1, htent a, hpart3, hpart4, hpart5, hpart6, hpart7, hpart8, hpart9, hpart10, hpart11⟩
  /- @proof-region region.target-node.session.4954a3889ef3fb44 end -/

end
end Statlib.Imported

