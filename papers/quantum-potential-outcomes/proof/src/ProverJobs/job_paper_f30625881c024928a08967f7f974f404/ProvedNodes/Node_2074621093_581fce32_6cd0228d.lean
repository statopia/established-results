import Lean
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Vocabulary
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Base
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.ProvedNodes.Node_2219935029_ab0c2ada_b28cd750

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
theorem fixed_array_assignment_variance_581fce32 : ∀ {n : ℕ} {A : Type*} [Fintype A] (hn : 2 ≤ n)
    (s : A → ℕ) (s_pos : ∀ g : A, 0 < s g)
    (s_total : (∑ g : A, s g) = n)
    (P : FiniteLaw (Allocation n s))
    (uniform : ∀ gamma : Allocation n s,
      P.mass gamma = 1 / (Fintype.card (Allocation n s) : ℝ))
    (x : Fin n → A → ℝ) (c : A → ℝ),
    let L : Allocation n s → A → ℝ := fun gamma g =>
      (∑ i ∈ assignedUnits gamma.val g, x i g) / (s g : ℝ)
    let D : Allocation n s → ℝ := fun gamma => ∑ g : A, c g * L gamma g
    let t : Fin n → ℝ := fun i => ∑ g : A, c g * x i g
    let E : (Allocation n s → ℝ) → ℝ := fun F =>
      ∑ gamma : Allocation n s, P.mass gamma * F gamma
    let varP : (Allocation n s → ℝ) → ℝ := fun F =>
      E (fun gamma => (F gamma - E F) ^ (2 : ℕ))
    varP D =
      (∑ g : A, (c g ^ (2 : ℕ) / (s g : ℝ)) * populationVariance (fun i : Fin n => x i g)) -
        populationVariance t / (n : ℝ) := by
  /- @proof-region region.target-node.session.3efacf57b0c07923 begin -/
  classical
  intro n A inst hn s s_pos s_total P uniform x c L D t E varP
  let Z (i : Fin n) (g : A) (γ : Allocation n s) : ℝ :=
    @ite ℝ (γ.val i = g) (Classical.propDecidable _) 1 0
  obtain ⟨hfirst, hsecond⟩ := complete_randomization_inclusion_ab0c2ada hn s s_pos s_total P uniform
  change (∀ i g, E (Z i g) = (s g : ℝ) / (n : ℝ)) at hfirst
  change (∀ (i j : Fin n) (g h : A), i ≠ j →
    E (fun γ => Z i g γ * Z j h γ) =
      (s g : ℝ) * ((s h : ℝ) - @ite ℝ (g = h) (Classical.propDecidable _) 1 0) /
        ((n : ℝ) * ((n : ℝ) - 1))) at hsecond
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs0 (g : A) : (s g : ℝ) ≠ 0 := by
    exact_mod_cast (show s g ≠ 0 by have := s_pos g; omega)
  let θ (g : A) : ℝ := populationMean (fun i => x i g)
  let u (i : Fin n) (g : A) : ℝ := x i g - θ g
  have hzero (g : A) : (∑ i : Fin n, u i g) = 0 := by
    change (∑ i : Fin n, (x i g - θ g)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    dsimp [θ, populationMean]
    field_simp <;> ring
  have hfilter (γ : Allocation n s) (g : A) (f : Fin n → ℝ) :
      (∑ i ∈ assignedUnits γ.val g, f i) = ∑ i : Fin n, Z i g γ * f i := by
    unfold assignedUnits
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : γ.val i = g <;> simp [Z, h]
  have hcenter (γ : Allocation n s) (g : A) :
      L γ g - θ g = (∑ i : Fin n, Z i g γ * u i g) / (s g : ℝ) := by
    change (∑ i ∈ assignedUnits γ.val g, x i g) / (s g : ℝ) - θ g = _
    rw [← hfilter]
    dsimp [u]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, γ.property g]
    field_simp [hs0 g]
  have hLmean (g : A) : E (fun γ => L γ g) = θ g := by
    change (∑ γ, P.mass γ * ((∑ i ∈ assignedUnits γ.val g, x i g) / (s g : ℝ))) = θ g
    simp only [hfilter, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (i : Fin n) :
        (∑ γ, P.mass γ * (Z i g γ * x i g)) = E (Z i g) * x i g := by
      change _ = (∑ γ, P.mass γ * Z i g γ) * x i g
      simp only [Finset.sum_mul, mul_assoc]
    simp only [hterm, hfirst, ← Finset.mul_sum]
    dsimp [θ, populationMean]
    field_simp [hs0 g]
  have hDmean : E D = ∑ g : A, c g * θ g := by
    change (∑ γ, P.mass γ * (∑ g : A, c g * L γ g)) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g hg
    rw [← hLmean]
    change _ = c g * ∑ γ, P.mass γ * L γ g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    ring
  let N : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  let q (g h : A) : ℝ :=
    (s g : ℝ) * ((s h : ℝ) - @ite ℝ (g = h) (Classical.propDecidable _) 1 0) / N
  let p (g h : A) : ℝ := if g = h then (s g : ℝ) / (n : ℝ) else 0
  let T (g h : A) : ℝ := ∑ i : Fin n, u i g * u i h
  have hdiag (i : Fin n) (g h : A) : E (fun γ => Z i g γ * Z i h γ) = p g h := by
    by_cases he : g = h
    · subst h
      have hh : (fun γ => Z i g γ * Z i g γ) = Z i g := by
        funext γ
        by_cases hγ : γ.val i = g <;> simp [Z, hγ]
      rw [hh, hfirst]
      simp [p]
    · have hh : (fun γ => Z i g γ * Z i h γ) = fun _ => 0 := by
        funext γ
        by_cases hγ : γ.val i = g
        · simp [Z, hγ, he]
        · simp [Z, hγ]
      rw [hh]
      simp [E, p, he]
  have hpair (i j : Fin n) (g h : A) :
      E (fun γ => Z i g γ * Z j h γ) = q g h + (if j = i then p g h - q g h else 0) := by
    by_cases hij : j = i
    · subst j
      rw [hdiag, if_pos rfl]
      ring
    · rw [hsecond i j g h (Ne.symm hij), if_neg hij, add_zero]
  have hmoment (g h : A) :
      E (fun γ => (L γ g - θ g) * (L γ h - θ h)) =
        (∑ i : Fin n, ∑ j : Fin n, u i g * u j h * E (fun γ => Z i g γ * Z j h γ)) /
          ((s g : ℝ) * (s h : ℝ)) := by
    change (∑ γ, P.mass γ * ((L γ g - θ g) * (L γ h - θ h))) = _
    simp only [hcenter, div_mul_div_comm]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    change (∑ γ, _) = u i g * u j h * ∑ γ, P.mass γ * (Z i g γ * Z j h γ)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    ring
  have hreduce (g h : A) :
      (∑ i : Fin n, ∑ j : Fin n, u i g * u j h * E (fun γ => Z i g γ * Z j h γ)) =
        T g h * (p g h - q g h) := by
    simp only [hpair, mul_add, Finset.sum_add_distrib]
    have hbase : (∑ i : Fin n, ∑ j : Fin n, u i g * u j h * q g h) = 0 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hzero, mul_zero, zero_mul,
        Finset.sum_const_zero]
    rw [hbase, zero_add]
    have hselect (i : Fin n) :
        (∑ j : Fin n, u i g * u j h * (if j = i then p g h - q g h else 0)) =
          u i g * u i h * (p g h - q g h) := by
      calc
        _ = ∑ j : Fin n, if j = i then u i g * u j h * (p g h - q g h) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hij : j = i <;> simp [hij]
        _ = _ := by simp
    simp only [hselect, T, Finset.sum_mul]
  have hcov (g h : A) :
      E (fun γ => (L γ g - θ g) * (L γ h - θ h)) =
        (if g = h then T g h / ((s g : ℝ) * ((n : ℝ) - 1)) else 0) - T g h / N := by
    rw [hmoment, hreduce]
    by_cases he : g = h
    · subst h
      simp only [p, q, if_pos rfl, N, if_true, eq_self]
      field_simp [hs0 g, hn0, hn1] <;> ring
    · simp only [p, q, if_neg he, N, sub_zero]
      field_simp [hs0 g, hs0 h, hn0, hn1] <;> ring
  have hcontrast (γ : Allocation n s) :
      D γ - E D = ∑ g : A, c g * (L γ g - θ g) := by
    rw [hDmean]
    change (∑ g : A, c g * L γ g) - (∑ g : A, c g * θ g) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsquare (a : A → ℝ) :
      (∑ g : A, c g * a g) ^ 2 = ∑ g : A, ∑ h : A, c g * c h * (a g * a h) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro h hh
    ring
  have hvarexp : varP D = ∑ g : A, ∑ h : A,
      c g * c h * E (fun γ => (L γ g - θ g) * (L γ h - θ h)) := by
    change (∑ γ, P.mass γ * (D γ - E D) ^ 2) = _
    simp only [hcontrast, hsquare, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    change (∑ γ, _) = c g * c h * ∑ γ, P.mass γ * ((L γ g - θ g) * (L γ h - θ h))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    ring
  have hdiagSum (g : A) :
      (∑ h : A, c g * c h * (if g = h then T g h / ((s g : ℝ) * ((n : ℝ) - 1)) else 0)) =
        (c g ^ 2 / (s g : ℝ)) * populationVariance (fun i : Fin n => x i g) := by
    calc
      _ = ∑ h : A, if g = h then c g * c h * (T g h / ((s g : ℝ) * ((n : ℝ) - 1))) else 0 := by
        apply Finset.sum_congr rfl
        intro h hh
        by_cases he : g = h <;> simp [he]
      _ = c g * c g * (T g g / ((s g : ℝ) * ((n : ℝ) - 1))) := by simp
      _ = _ := by
        have hvar : populationVariance (fun i : Fin n => x i g) = T g g / ((n : ℝ) - 1) := by
          simp only [populationVariance, pow_two, T, u, θ]
        rw [hvar]
        field_simp [hs0 g, hn1] <;> ring
  have htmean : populationMean t = ∑ g : A, c g * θ g := by
    change (∑ i : Fin n, ∑ g : A, c g * x i g) / (n : ℝ) = _
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [θ, populationMean, Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  have htcenter (i : Fin n) : t i - populationMean t = ∑ g : A, c g * u i g := by
    rw [htmean]
    change (∑ g : A, c g * x i g) - (∑ g : A, c g * θ g) = _
    simp only [u, mul_sub, Finset.sum_sub_distrib]
  have hcorrection : (∑ g : A, ∑ h : A, c g * c h * (T g h / N)) =
      populationVariance t / (n : ℝ) := by
    rw [populationVariance, div_div]
    have hN : ((n : ℝ) - 1) * (n : ℝ) = N := by dsimp [N]; ring
    rw [hN]
    simp only [htcenter, hsquare, T]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp only [Finset.mul_sum]
    calc
      (∑ g : A, ∑ h : A, ∑ i : Fin n, c g * c h * (u i g * u i h)) =
          ∑ g : A, ∑ i : Fin n, ∑ h : A, c g * c h * (u i g * u i h) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    varP D = ∑ g : A, ∑ h : A, c g * c h *
        ((if g = h then T g h / ((s g : ℝ) * ((n : ℝ) - 1)) else 0) - T g h / N) := by
      rw [hvarexp]
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro h hh
      rw [hcov g h]
    _ = _ := by
      have hsplit (g h : A) : c g * c h *
          ((if g = h then T g h / ((s g : ℝ) * ((n : ℝ) - 1)) else 0) - T g h / N) =
          c g * c h * (if g = h then T g h / ((s g : ℝ) * ((n : ℝ) - 1)) else 0) -
            c g * c h * (T g h / N) := mul_sub _ _ _
      simp only [hsplit, Finset.sum_sub_distrib, hdiagSum, hcorrection]
  /- @proof-region region.target-node.session.3efacf57b0c07923 end -/

end
end Statlib.Imported

