import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ExternalNodes.Node_0c41d0daa42d40a892ea

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem count_group_privacy_8cfb2613 : ∀ {n k m : ℕ} (hn : 0 < n) (epsilon delta : ℝ)
    (hepsilon : 0 ≤ epsilon) (hdelta : delta ∈ Set.Ico (0 : ℝ) 1)
    (M : Kernel (Fin n → Fin k) (Vec m))
    (hM : CategoricalLowerBound.Private epsilon delta M),
    let Counts := { a : Fin k → ℕ // (∑ i : Fin k, a i) = n }
    let counts : (Fin n → Fin k) → Counts := fun y =>
      ⟨_root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts y, by
        simpa [_root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts] using
          (@Finset.sum_card_fiberwise_eq_card_filter (Fin n) (Fin k)
            (fun i j => Classical.propDecidable (i = j)) Finset.univ Finset.univ y)⟩
    ∃ Q : Counts → ProbabilityMeasure (Vec m),
      (∀ P : ProbabilityMeasure (Fin k),
        let iid := Measure.pi (fun _ : Fin n => (P : Measure (Fin k)))
        iid.bind (fun y : Fin n → Fin k => M y) =
          iid.bind (fun y : Fin n → Fin k => (Q (counts y) : Measure (Vec m)))) ∧
      (∀ (a b : Counts) (A : Set (Vec m)), MeasurableSet A →
        let r : ℕ := ∑ i : Fin k, (a.val i - b.val i)
        (Q a : Measure (Vec m)) A ≤
          ENNReal.ofReal (Real.exp ((r : ℝ) * epsilon)) * (Q b : Measure (Vec m)) A +
            ENNReal.ofReal (delta * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * epsilon))) := by
  /- @proof-region region.target-node.session.fc18b4ba41c07ad6 begin -/
  classical
  intro n k m hn epsilon delta hepsilon hdelta M hM Counts counts
  obtain ⟨hpriv, hsymm, hiid⟩ :=
    _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.paper_50cde5a216c940e780cdd3ed3b2004e5
      epsilon delta hepsilon hdelta M (by exact hM)
  let S := _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.symmetrize M
  have hmarkov : IsMarkovKernel S := hpriv.1
  letI : IsMarkovKernel S := hmarkov
  have hc : ∀ x y, counts x = counts y → S x = S y := by
    intro x y h
    exact hsymm x y (congrArg Subtype.val h)
  have hp : CategoricalLowerBound.Private epsilon delta S := hpriv
  have hfiber (x : Fin n → Fin k) (i : Fin k) :
      (counts x).val i = (Finset.univ.filter (fun t => x t = i)).card := by
    dsimp only [counts, _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts]
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  have hsurj : Function.Surjective counts := by
    intro a
    have ha : Fintype.card (Σ i : Fin k, Fin (a.val i)) = n := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      exact a.property
    let e := (Fintype.equivFinOfCardEq ha).symm
    let x : Fin n → Fin k := fun t => (e t).1
    refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
    rw [hfiber]
    let f : Fin (a.val i) → ↥(Finset.univ.filter (fun t => x t = i)) := fun j =>
      ⟨e.symm ⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x]⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro j l h
        have h' := e.symm.injective (congrArg Subtype.val h)
        simpa using h'
      · intro t
        have ht : (e t.val).1 = i := (Finset.mem_filter.mp t.property).2
        have he : ∃ j : Fin (a.val i), e t.val = ⟨i, j⟩ := by
          generalize e t.val = p at ht ⊢
          cases p with
          | mk u z =>
            dsimp at ht
            subst u
            exact ⟨z, rfl⟩
        obtain ⟨j, hj⟩ := he
        exact ⟨j, Subtype.ext (by change e.symm ⟨i, j⟩ = t.val; simp [← hj])⟩
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  let rep (a : Counts) : Fin n → Fin k := (hsurj a).choose
  have hrep (a : Counts) : counts (rep a) = a := (hsurj a).choose_spec
  refine ⟨fun a => ⟨S (rep a), inferInstance⟩, ?_, ?_⟩
  · intro P
    dsimp only
    refine (hiid P).symm.trans ?_
    congr 1
    funext y
    exact hc y (rep (counts y)) (hrep (counts y)).symm
  · intro a b A hA
    dsimp only
    let R (x : Fin n → Fin k) : ℕ := ∑ i : Fin k, ((counts x).val i - b.val i)
    have hzero (x : Fin n → Fin k) (hx : R x = 0) : counts x = b := by
      have hle (i : Fin k) : (counts x).val i ≤ b.val i := by
        have h := (Finset.sum_eq_zero_iff.mp hx) i (Finset.mem_univ i)
        omega
      refine Subtype.ext (funext fun i => ?_)
      by_contra h
      have hlt : (counts x).val i < b.val i := by have := hle i; omega
      have hs := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      rw [(counts x).property, b.property] at hs
      exact (lt_irrefl n) hs
    have hstep (x : Fin n → Fin k) (hx : 0 < R x) :
        ∃ y, CategoricalLowerBound.Adjacent x y ∧ R y + 1 = R x := by
      obtain ⟨i, hi⟩ : ∃ i : Fin k, b.val i < (counts x).val i := by
        by_contra h
        push_neg at h
        have hz : R x = 0 := Finset.sum_eq_zero_iff.mpr (fun i _ => by have := h i; omega)
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin k, (counts x).val j < b.val j := by
        by_contra h
        push_neg at h
        have hs := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩
        rw [b.property, (counts x).property] at hs
        exact (lt_irrefl n) hs
      have hij : i ≠ j := by intro h; subst j; omega
      have htpos : 0 < (Finset.univ.filter (fun t => x t = i)).card := by
        rw [← hfiber]; omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp htpos
      have hxt := (Finset.mem_filter.mp ht).2
      let y : Fin n → Fin k := Function.update x t j
      have hadj : CategoricalLowerBound.Adjacent x y := by
        intro u v hu hv
        have hut : u = t := by
          by_contra h
          exact hu (Function.update_of_ne h j x).symm
        have hvt : v = t := by
          by_contra h
          exact hv (Function.update_of_ne h j x).symm
        exact hut.trans hvt.symm
      let F (l : Fin k) : Finset (Fin n) := Finset.univ.filter (fun u => x u = l)
      have hF (l : Fin k) :
          (Finset.univ.filter (fun u => y u = l)) =
            if j = l then insert t ((F l).erase t) else (F l).erase t := by
        apply Finset.ext
        intro u
        by_cases hu : u = t
        · subst u
          by_cases hjl : j = l <;> simp [y, hjl]
        · by_cases hjl : j = l <;> simp [y, F, hu, hjl, Function.update_of_ne]
      have hci : (counts y).val i = (counts x).val i - 1 := by
        rw [hfiber y, hF, if_neg hij.symm, Finset.card_erase_of_mem ht, hfiber x]
      have hnot (l : Fin k) (hl : l ≠ i) : t ∉ F l := by
        simp [F, hxt, Ne.symm hl]
      have hcj : (counts y).val j = (counts x).val j + 1 := by
        rw [hfiber y, hF, if_pos rfl, Finset.erase_eq_of_notMem (hnot j hij.symm),
          Finset.card_insert_of_notMem (hnot j hij.symm), hfiber x]
      have hcl (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) :
          (counts y).val l = (counts x).val l := by
        rw [hfiber y, hF, if_neg hlj.symm, Finset.erase_eq_of_notMem (hnot l hli), hfiber x]
      let U : Finset (Fin k) := Finset.univ.erase i
      let D (z : Fin n → Fin k) (l : Fin k) := (counts z).val l - b.val l
      have hsplit (z : Fin n → Fin k) :
          (∑ l ∈ U.erase j, D z l) + D z j + D z i = R z := by
        rw [Finset.sum_erase_add U (D z) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        exact Finset.sum_erase_add Finset.univ (D z) (Finset.mem_univ i)
      have hsame : (∑ l ∈ U.erase j, D y l) = ∑ l ∈ U.erase j, D x l := by
        apply Finset.sum_congr rfl
        intro l hl
        dsimp only [D]
        rw [hcl l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1]
      have hDi : D y i + 1 = D x i := by dsimp only [D]; omega
      have hDj : D y j = D x j := by dsimp only [D]; omega
      refine ⟨y, hadj, ?_⟩
      rw [← hsplit y, ← hsplit x, hsame, hDj]
      omega
    let E (s : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((s : ℝ) * epsilon))
    let G (s : ℕ) : ℝ := ∑ j ∈ Finset.range s, Real.exp ((j : ℝ) * epsilon)
    let B (s : ℕ) : ℝ≥0∞ := ENNReal.ofReal (delta * G s)
    let c := ENNReal.ofReal (Real.exp epsilon)
    let d := ENNReal.ofReal delta
    have hexp (s : ℕ) : Real.exp (((s + 1 : ℕ) : ℝ) * epsilon) =
        Real.exp epsilon * Real.exp ((s : ℝ) * epsilon) := by
      rw [show (((s + 1 : ℕ) : ℝ) * epsilon) = epsilon + (s : ℝ) * epsilon by
        push_cast
        ring, Real.exp_add]
    have hE (s : ℕ) : E (s + 1) = c * E s := by
      dsimp only [E, c]
      rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hG (s : ℕ) : G (s + 1) = Real.exp epsilon * G s + 1 := by
      dsimp only [G]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [hexp, Nat.cast_zero, zero_mul, Real.exp_zero]
    have hB (s : ℕ) : B (s + 1) = c * B s + d := by
      have hg : 0 ≤ G s := Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
      have hd : 0 ≤ delta := hdelta.1
      dsimp only [B, c, d]
      rw [hG, show delta * (Real.exp epsilon * G s + 1) =
        Real.exp epsilon * (delta * G s) + delta by ring,
        ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (mul_nonneg hd hg)) hd,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hgroup (s : ℕ) (x : Fin n → Fin k) (hx : R x = s) :
        S x A ≤ E s * S (rep b) A + B s := by
      induction s generalizing x with
      | zero =>
        rw [hc x (rep b) ((hzero x hx).trans (hrep b).symm)]
        simp [E, B, G]
      | succ s ih =>
        obtain ⟨y, hxy, hy⟩ := hstep x (by omega)
        have hy' : R y = s := by omega
        calc
          S x A ≤ c * S y A + d := hp.2 x y A hxy hA
          _ ≤ c * (E s * S (rep b) A + B s) + d :=
            add_le_add_left (by gcongr; exact ih y hy') d
          _ = E (s + 1) * S (rep b) A + B (s + 1) := by
            rw [hE, hB, mul_add, mul_assoc, add_assoc]
    have hr : R (rep a) = ∑ i : Fin k, (a.val i - b.val i) := by
      dsimp only [R]
      rw [hrep a]
    exact hgroup _ (rep a) hr
  /- @proof-region region.target-node.session.fc18b4ba41c07ad6 end -/

end Statlib.Imported

