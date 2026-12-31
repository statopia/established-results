import Lean
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Vocabulary
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Base

namespace PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance
open ExactFinitePopulationVariance

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance

set_option autoImplicit false in
theorem conditional_product_score_moments_ae833a7c : ∀ {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i : I, Fintype (T i)]
    (L : FiniteLaw ((i : I) → T i))
    (f : (i : I) → T i → ℝ) (a : I → ℝ),
    let p : (i : I) → T i → ℝ := fun i y => by
      classical
      exact ∑ z ∈ (Finset.univ.filter fun z : (j : I) → T j => z i = y), L.mass z
    (∀ z : (i : I) → T i, L.mass z = ∏ i : I, p i (z i)) →
      let H : ((i : I) → T i) → ℝ := fun z => ∑ i : I, a i * f i (z i)
      let m : I → ℝ := fun i => ∑ y : T i, p i y * f i y
      let v : I → ℝ := fun i => ∑ y : T i, p i y * (f i y - m i) ^ (2 : ℕ)
      let E : (((i : I) → T i) → ℝ) → ℝ :=
        fun F => ∑ z : (i : I) → T i, L.mass z * F z
      (E H = ∑ i : I, a i * m i) ∧
        (E (fun z => (H z - E H) ^ (2 : ℕ)) = ∑ i : I, a i ^ (2 : ℕ) * v i) := by
  /- @proof-region region.target-node.session.798b0bc097829454 begin -/
  classical
  intro I _ _ T _ L f a p hprod H m v E
  have hmarg (i : I) (q : T i → ℝ) :
      (∑ z : (j : I) → T j, L.mass z * q (z i)) = ∑ y : T i, p i y * q y := by
    symm
    calc
      (∑ y : T i, p i y * q y) =
          ∑ y : T i, ∑ z ∈ Finset.univ.filter (fun z : (j : I) → T j => z i = y),
            L.mass z * q (z i) := by
        apply Finset.sum_congr rfl
        intro y _
        change (∑ z ∈ Finset.univ.filter (fun z : (j : I) → T j => z i = y),
          L.mass z) * q y = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        have hzy : z i = y := (Finset.mem_filter.mp hz).2
        rw [hzy]
      _ = _ := by
        simpa using Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ
          (fun z : (j : I) → T j => z i) (fun z => L.mass z * q (z i))
  have htotal (i : I) : (∑ y : T i, p i y) = 1 := by
    simpa only [mul_one, L.total] using (hmarg i (fun _ => 1)).symm
  have hmean : E H = ∑ i : I, a i * m i := by
    change (∑ z : (j : I) → T j, L.mass z * (∑ i : I, a i * f i (z i))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ z : (j : I) → T j, L.mass z * (a i * f i (z i))) =
          ∑ z : (j : I) → T j, a i * (L.mass z * f i (z i)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = a i * m i := by
        rw [← Finset.mul_sum, hmarg i (f i)]
  let r (i : I) (y : T i) : ℝ := f i y - m i
  have hr (i : I) : (∑ y : T i, p i y * r i y) = 0 := by
    change (∑ y : T i, p i y * (f i y - m i)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
    change m i - m i = 0
    exact sub_self _
  have hfactor (g : (i : I) → T i → ℝ) :
      (∑ z : (j : I) → T j, ∏ k : I, g k (z k)) = ∏ k : I, ∑ y : T k, g k y := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  let modAt (i : I) (k : I) (y : T k) : ℝ :=
    if h : k = i then r i (h ▸ y) else 1
  have hmod_self (i : I) (y : T i) : modAt i i y = r i y := by simp [modAt]
  have hmod_other (i k : I) (h : k ≠ i) (y : T k) : modAt i k y = 1 := by
    simp [modAt, h]
  have hmod_prod (i : I) (z : (k : I) → T k) :
      (∏ k : I, modAt i k (z k)) = r i (z i) := by
    rw [Finset.prod_eq_single i, hmod_self]
    · intro k _ hki
      exact hmod_other i k hki (z k)
    · simp
  have hcross (i j : I) (hij : i ≠ j) :
      (∑ z : (k : I) → T k, L.mass z * (r i (z i) * r j (z j))) = 0 := by
    let g (k : I) (y : T k) := p k y * (modAt i k y * modAt j k y)
    have hgi : (∑ y : T i, g i y) = 0 := by
      simpa only [g, hmod_self, hmod_other j i hij, mul_one] using hr i
    calc
      (∑ z : (k : I) → T k, L.mass z * (r i (z i) * r j (z j))) =
          ∑ z : (k : I) → T k, ∏ k : I, g k (z k) := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [g, Finset.prod_mul_distrib, hmod_prod, hprod]
      _ = ∏ k : I, ∑ y : T k, g k y := hfactor g
      _ = 0 := by
        rw [← Finset.prod_erase_mul Finset.univ (fun k => ∑ y : T k, g k y)
          (Finset.mem_univ i), hgi, mul_zero]
  have hcenter (z : (i : I) → T i) : H z - E H = ∑ i : I, a i * r i (z i) := by
    rw [hmean]
    change (∑ i : I, a i * f i (z i)) - (∑ i : I, a i * m i) = _
    simp only [r, mul_sub, Finset.sum_sub_distrib]
  let b (i : I) (z : (k : I) → T k) := a i * r i (z i)
  have hpair (i j : I) :
      (∑ z : (k : I) → T k, L.mass z * (b i z * b j z)) =
        (a i * a j) * ∑ z : (k : I) → T k, L.mass z * (r i (z i) * r j (z j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [b]
    ring
  have hdiag (i : I) :
      (∑ z : (k : I) → T k, L.mass z * (b i z * b i z)) = a i ^ 2 * v i := by
    rw [hpair]
    simp only [← pow_two]
    rw [hmarg i (fun y => r i y ^ 2)]
  refine ⟨hmean, ?_⟩
  change (∑ z : (k : I) → T k, L.mass z * (H z - E H) ^ 2) = _
  calc
    (∑ z : (k : I) → T k, L.mass z * (H z - E H) ^ 2) =
        ∑ z : (k : I) → T k, ∑ i : I, ∑ j : I, L.mass z * (b i z * b j z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hcenter]
      change L.mass z * (∑ i : I, b i z) ^ 2 = _
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ i : I, a i ^ 2 * v i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji
        rw [hpair, hcross i j (Ne.symm hji), mul_zero]
      · simp
  /- @proof-region region.target-node.session.798b0bc097829454 end -/

end
end Statlib.Imported

