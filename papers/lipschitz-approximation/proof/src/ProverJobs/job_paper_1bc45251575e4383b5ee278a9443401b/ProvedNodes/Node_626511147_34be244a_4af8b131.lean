import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_626511147_34be244a : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := hj j
    let m : ℝ := mjk j k
    let ap : ℝ := coeffPlus a
    let am : ℝ := coeffMinus a
    let V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
    let R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, -ap, -ap],
          ![0, 0, 0, -am, -am],
          ![0, 0, 0, 1, -1]]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, ap * h / 2, am * h / 2, m]
    let b2 : Fin 10 → ℝ := 0
    let beta : Fin 10 → ℝ := V2.mulVec c1 + b2
    ∀ T : Finset (Fin 10), T ∈ admissibleSet (V2 * R1) beta →
      (¬ ((1 : Fin 10) ∈ T ∧ (2 : Fin 10) ∈ T) ∧
          ¬ ((3 : Fin 10) ∈ T ∧ (4 : Fin 10) ∈ T) ∧
          ¬ ((5 : Fin 10) ∈ T ∧ (6 : Fin 10) ∈ T) ∧
          ¬ ((7 : Fin 10) ∈ T ∧ (8 : Fin 10) ∈ T)) ∧
        (∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → (∑ l : Fin 6, V2 i l * V2 i' l) = 0) ∧
        (∀ i ∈ T, Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) = 1) := by
  /- @proof-region region.target-node.session.a16eabb9f66ddd15 begin -/
  intro j k a
  intro h m ap am V2 R1 c1 b2 beta
  intro T hT
  obtain ⟨-, hT⟩ := Finset.mem_filter.mp hT
  have h0 : V2 0 = ![1, 0, 0, 0, 0, 0] := rfl
  have h1 : V2 1 = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0] := rfl
  have h2 : V2 2 = ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0] := rfl
  have h3 : V2 3 = ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0] := rfl
  have h4 : V2 4 = ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0] := rfl
  have h5 : V2 5 = ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] := rfl
  have h6 : V2 6 = ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0] := rfl
  have h7 : V2 7 = ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0] := rfl
  have h8 : V2 8 = ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0] := rfl
  have h9 : V2 9 = ![0, 0, 0, 0, 0, 1] := rfl
  have hbeta : beta = V2.mulVec c1 + b2 := rfl
  have hb2 : b2 = 0 := rfl
  have hrow : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
      ∀ l' : Fin 5, (V2 * R1) i l' = - (V2 * R1) i' l' := by
    intro i i' hii l'
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [hii l]; ring)
  have hbet : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
      beta i = - beta i' := by
    intro i i' hii
    rw [hbeta]
    simp only [hb2, Pi.add_apply, Pi.zero_apply, add_zero]
    simp only [Matrix.mulVec]
    show (∑ j : Fin 6, V2 i j * c1 j) = -(∑ j : Fin 6, V2 i' j * c1 j)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [hii l]; ring)
  have p12 : ∀ l : Fin 6, V2 1 l = - V2 2 l := by
    intro l
    rw [h1, h2]
    fin_cases l <;> simp
  have p34 : ∀ l : Fin 6, V2 3 l = - V2 4 l := by
    intro l
    rw [h3, h4]
    fin_cases l <;> simp
  have p56 : ∀ l : Fin 6, V2 5 l = - V2 6 l := by
    intro l
    rw [h5, h6]
    fin_cases l <;> simp
  have p78 : ∀ l : Fin 6, V2 7 l = - V2 8 l := by
    intro l
    rw [h7, h8]
    fin_cases l <;> simp
  have pairEq : ∀ (i i' : Fin 10), (∀ l : Fin 6, V2 i l = - V2 i' l) →
      ((V2 * R1) i, beta i) = - ((V2 * R1) i', beta i') := by
    intro i i' hii
    have hr : (V2 * R1) i = - ((V2 * R1) i') := funext (fun l' => hrow i i' hii l')
    have hb : beta i = - beta i' := hbet i i' hii
    rw [hr, hb]
    rfl
  have h12 : ¬ ((1 : Fin 10) ∈ T ∧ (2 : Fin 10) ∈ T) := by
    rintro ⟨ha, hb⟩
    exact (hT 1 ha 2 hb (by decide)) (pairEq 1 2 p12)
  have h34 : ¬ ((3 : Fin 10) ∈ T ∧ (4 : Fin 10) ∈ T) := by
    rintro ⟨ha, hb⟩
    exact (hT 3 ha 4 hb (by decide)) (pairEq 3 4 p34)
  have h56 : ¬ ((5 : Fin 10) ∈ T ∧ (6 : Fin 10) ∈ T) := by
    rintro ⟨ha, hb⟩
    exact (hT 5 ha 6 hb (by decide)) (pairEq 5 6 p56)
  have h78 : ¬ ((7 : Fin 10) ∈ T ∧ (8 : Fin 10) ∈ T) := by
    rintro ⟨ha, hb⟩
    exact (hT 7 ha 8 hb (by decide)) (pairEq 7 8 p78)
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    have hsn : (Real.sqrt 2) ≠ 0 := by positivity
    field_simp
    nlinarith [hs2]
  let gi : Fin 10 → Fin 6 := ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5]
  have hgi : gi = ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5] := rfl
  let Bs : Fin 6 → Fin 6 → ℝ :=
    !![1, 0, 0, 0, 0, 0;
      0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0;
      0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0;
      0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0;
      0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0;
      0, 0, 0, 0, 0, 1]
  let sg : Fin 10 → ℝ := ![1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  have hsg : sg = ![1, 1, -1, 1, -1, 1, -1, 1, -1, 1] := rfl
  have hBs0 : Bs 0 = ![1, 0, 0, 0, 0, 0] := rfl
  have hBs1 : Bs 1 = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0] := rfl
  have hBs2 : Bs 2 = ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0] := rfl
  have hBs3 : Bs 3 = ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] := rfl
  have hBs4 : Bs 4 = ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0] := rfl
  have hBs5 : Bs 5 = ![0, 0, 0, 0, 0, 1] := rfl
  have hVA : ∀ (u : Fin 10) (l : Fin 6), V2 u l = sg u * Bs (gi u) l := by
    intro u l
    fin_cases u <;> fin_cases l <;>
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsg, hgi,
        hBs0, hBs1, hBs2, hBs3, hBs4, hBs5] <;> ring
  have hBorth : ∀ (c : ℝ) (k k' : Fin 6),
      (∑ l : Fin 6, c * (Bs k l * Bs k' l)) = if k = k' then c else 0 := by
    intro c k k'
    rw [huniv]
    fin_cases k <;> fin_cases k' <;>
      simp [hBs0, hBs1, hBs2, hBs3, hBs4, hBs5, hsq]
    all_goals ring
  have hBsnorm : ∀ k : Fin 6, (∑ l : Fin 6, Bs k l * Bs k l) = 1 := by
    intro k
    have h := hBorth 1 k k
    simpa using h
  have hgsq : ∀ u : Fin 10, sg u * sg u = 1 := by
    intro u
    fin_cases u <;> simp [hsg]
  have hsign : ∀ (s x : ℝ), s * s = 1 → (s * x) * (s * x) = x * x := by
    intro s x h
    calc (s * x) * (s * x) = (s * s) * (x * x) := by ring
      _ = x * x := by rw [h, one_mul]
  have hnormsum : ∀ u : Fin 10, (∑ l : Fin 6, (V2 u l) ^ 2) = 1 := by
    intro u
    have hpp : ∀ l : Fin 6, (V2 u l) * (V2 u l) = Bs (gi u) l * Bs (gi u) l := by
      intro l
      rw [hVA u l]
      exact hsign (sg u) (Bs (gi u) l) (hgsq u)
    calc (∑ l : Fin 6, (V2 u l) ^ 2) = ∑ l : Fin 6, (V2 u l) * (V2 u l) := by
          apply Finset.sum_congr rfl
          intro l _
          ring
      _ = ∑ l : Fin 6, Bs (gi u) l * Bs (gi u) l := by
          apply Finset.sum_congr rfl
          intro l _
          exact hpp l
      _ = 1 := hBsnorm (gi u)
  have horth : ∀ a b : Fin 10, gi a ≠ gi b →
      (∑ l : Fin 6, V2 a l * V2 b l) = 0 := by
    intro a b hg
    have hstep : (∑ l : Fin 6, V2 a l * V2 b l)
        = ∑ l : Fin 6, (sg a * sg b) * (Bs (gi a) l * Bs (gi b) l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hVA a l, hVA b l]
      ring
    rw [hstep, hBorth (sg a * sg b) (gi a) (gi b)]
    exact if_neg hg
  refine ⟨⟨h12, h34, h56, h78⟩, ?_, ?_⟩
  · intro i hi i' hi' hne
    have hpairs : ∀ a b : Fin 10, gi a = gi b → a ≠ b →
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
          (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨ (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 7) := by
      decide
    by_cases hgg : gi i = gi i'
    · have hpt : ∀ l : Fin 6, V2 i l = - V2 i' l := by
        rcases hpairs i i' hgg hne with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
          ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1; subst e2; exact p12
        · subst e1; subst e2; intro l; rw [p12 l]; ring
        · subst e1; subst e2; exact p34
        · subst e1; subst e2; intro l; rw [p34 l]; ring
        · subst e1; subst e2; exact p56
        · subst e1; subst e2; intro l; rw [p56 l]; ring
        · subst e1; subst e2; exact p78
        · subst e1; subst e2; intro l; rw [p78 l]; ring
      exact absurd (pairEq i i' hpt) (hT i hi i' hi' hne)
    · exact horth i i' hgg
  · intro i hi
    rw [hnormsum i]
    simpa using Real.sqrt_sq (show (0 : ℝ) ≤ 1 by norm_num)
  /- @proof-region region.target-node.session.a16eabb9f66ddd15 end -/

end Statlib.Imported

