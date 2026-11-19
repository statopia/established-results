import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3129725550_ec57136a_be590043

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_1846549342_b302cf1f : ∀ (d K M u : ℕ) (α τ : Fin d → ℕ) (a : ℝ)
    (phi : (Fin (d + u) → ℝ) → ℝ)
    (e : FeatureIdx d α u ≃ Fin (d + u))
    (F : (Fin d → ℝ) → ℝ)
    (hK : 2 ≤ K) (hM : 1 ≤ M) (halpha : miSum α ≤ u)
    (hphi_zero : ∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
      (∃ k : Fin (d + u), z k = 0) → phi z = 0)
    (hphi_err : ∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
      |phi z - ∏ k : Fin (d + u), z k| ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))))
    (hfeat : ∀ (eps : {j : Fin d // 1 ≤ α j} → Fin 2) (x : Fin d → ℝ),
      x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) ∈
        Set.Icc (0 : Fin (d + u) → ℝ) 1)
    (hF : ∀ x : Fin d → ℝ,
      F x = a * (1 / (K : ℝ)) ^ (miSum α) *
        ∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
            phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))),
    (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      |F x - a * Psi K τ x * miPow (x - xGrid K τ) α| ≤
        |a| * (1 / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ (-(2 * (M : ℤ)))) ∧
    (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K τ x = 0 → F x = 0) := by
  /- @proof-region region.target-node.session.22b1c8af26177f34 begin -/
  classical
  intro d K M u α τ a phi e F hK hM halpha hphi_zero hphi_err hrange hF
  have aux : (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        (|F x - a * Psi K τ x * miPow (x - xGrid K τ) α| ≤
            |a| * (1 / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ (-(2 * (M : ℤ))) ∧
          (Psi K τ x = 0 → F x = 0))) →
      ((∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
          |F x - a * Psi K τ x * miPow (x - xGrid K τ) α| ≤
            |a| * (1 / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ (-(2 * (M : ℤ)))) ∧
        (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K τ x = 0 → F x = 0)) :=
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  apply aux
  intro x hx
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hHpsi : ∀ j : Fin d, featureH K τ x j = psi (featureU K τ x j) := by
    intro j
    have h := (statopia_math_node_3129725550_ec57136a (featureU K τ x j)).1.2.2.2.2.2.1
    simpa [featureH, psi] using h
  have hPsiprod : Psi K τ x = ∏ j : Fin d, featureH K τ x j := by
    simp only [Psi]
    exact Finset.prod_congr rfl (fun j _ => (hHpsi j).symm)
  have hV0V1 : ∀ j : Fin d, featureV0 K τ x j * featureV1 K τ x j = 0 := by
    intro j
    have h := (statopia_math_node_3129725550_ec57136a (featureU K τ x j)).1.2.2.2.2.1
    simpa [featureV0, featureV1] using h
  refine ⟨?_, ?_⟩
  · have hkey : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
            ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k))
        = (K : ℝ) ^ (miSum α) * Psi K τ x * miPow (x - xGrid K τ) α := by
      have hsub : ∀ (G : {j : Fin d // 1 ≤ α j} → ℝ),
          (∏ j : {j : Fin d // 1 ≤ α j}, G j) =
            ∏ j : Fin d, (if h : 1 ≤ α j then G ⟨j, h⟩ else 1) := by
        intro G
        have h1 : (∏ j : {j : Fin d // 1 ≤ α j}, G j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ α j),
              (if h : 1 ≤ α j then G ⟨j, h⟩ else 1) :=
          Finset.prod_bij (f := fun a : {j : Fin d // 1 ≤ α j} => G a)
            (g := fun j : Fin d => if h : 1 ≤ α j then G ⟨j, h⟩ else 1)
            (fun (a : {j : Fin d // 1 ≤ α j}) _ => a.1)
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun a1 _ a2 _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun a _ => by
              show G a = (if h : 1 ≤ α a.1 then G ⟨a.1, h⟩ else 1)
              rw [dif_pos a.2])
        have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ α j),
              (if h : 1 ≤ α j then G ⟨j, h⟩ else 1)) =
            ∏ j : Fin d, (if h : 1 ≤ α j then G ⟨j, h⟩ else 1) := by
          refine Finset.prod_subset (s₁ := Finset.univ.filter (fun j : Fin d => 1 ≤ α j))
            (s₂ := Finset.univ) (fun x _ => Finset.mem_univ x) ?_
          intro x _ hx
          exact dif_neg (by simpa using hx)
        rw [h1, h2]
      have hprod : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) =
            (∏ j : Fin d, featureH K τ x j) *
              ∏ j : {j : Fin d // 1 ≤ α j},
                (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1) := by
        intro eps
        have hre : (∏ i : FeatureIdx d α u, featureVec K α τ u eps x i)
            = ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k) :=
          Fintype.prod_equiv e (fun i : FeatureIdx d α u => featureVec K α τ u eps x i)
            (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) (fun i => by simp)
        rw [← hre, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
        have h3 : (∏ m : Fin (u - ∑ j : Fin d, α j),
            featureVec K α τ u eps x (Sum.inr (Sum.inr m))) = 1 := by
          simp [featureVec]
        rw [h3, mul_one]
        have hfirst : (∏ a : Fin d, featureVec K α τ u eps x (Sum.inl a)) =
            ∏ a : Fin d, featureH K τ x a :=
          Finset.prod_congr rfl (fun a _ => rfl)
        rw [hfirst]
        have h4 : (∏ j : Fin d, ∏ m : Fin (α j),
              featureVec K α τ u eps x (Sum.inr (Sum.inl ⟨j, m⟩))) =
            ∏ j : Fin d, (if h : 1 ≤ α j then
              (if eps ⟨j, h⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j)
              else 0) ^ (α j) := by
          apply Finset.prod_congr rfl
          intro j _
          have hpt : (∏ m : Fin (α j), featureVec K α τ u eps x (Sum.inr (Sum.inl ⟨j, m⟩))) =
              ∏ _m : Fin (α j), (if h : 1 ≤ α j then
                (if eps ⟨j, h⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j)
                else 0) := by
            apply Finset.prod_congr rfl
            intro m _
            rfl
          rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h4]
        have h5 : (∏ j : Fin d, (if h : 1 ≤ α j then
              (if eps ⟨j, h⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j) else 0) ^ (α j)) =
            ∏ j : Fin d, (if h : 1 ≤ α j then
              (if eps ⟨j, h⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j) ^ (α j) else 1) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases hp : 1 ≤ α j
          · rw [dif_pos hp, dif_pos hp]
          · rw [dif_neg hp, dif_neg hp]
            have h0 : α j = 0 := by omega
            rw [h0, pow_zero]
        rw [h5, ← hsub (fun j : {j : Fin d // 1 ≤ α j} =>
          (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1))]
      have hsign : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (∏ j : {j : Fin d // 1 ≤ α j}, (-1 : ℝ) ^ (α j.1 * (eps j).val)) =
            (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) := by
        intro eps
        exact Finset.prod_pow_eq_pow_sum Finset.univ
          (fun j : {j : Fin d // 1 ≤ α j} => α j.1 * (eps j).val) (-1 : ℝ)
      have hsplit : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
              (∏ j : {j : Fin d // 1 ≤ α j},
                (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1)) =
            ∏ j : {j : Fin d // 1 ≤ α j},
              ((-1 : ℝ) ^ (α j.1 * (eps j).val) *
                (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1)) := by
        intro eps
        rw [← hsign eps, ← Finset.prod_mul_distrib]
      have hinner : ∀ j : {j : Fin d // 1 ≤ α j},
          (∑ e : Fin 2, (-1 : ℝ) ^ (α j.1 * e.val) *
              (if e = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1)) =
            featureV0 K τ x j.1 ^ (α j.1) + (-1 : ℝ) ^ (α j.1) * featureV1 K τ x j.1 ^ (α j.1) := by
        intro j
        rw [Fin.sum_univ_two]
        simp
      have hh : ∀ j : Fin d, featureH K τ x j *
          (if h : 1 ≤ α j then
            (featureV0 K τ x j ^ (α j) + (-1 : ℝ) ^ (α j) * featureV1 K τ x j ^ (α j)) else 1) =
          featureH K τ x j * featureU K τ x j ^ (α j) := by
        intro j
        by_cases hp : 1 ≤ α j
        · rw [dif_pos hp]
          exact ((statopia_math_node_3129725550_ec57136a (featureU K τ x j)).2.2 (α j) hp).symm
        · rw [dif_neg hp]
          have h0 : α j = 0 := by omega
          rw [h0, pow_zero, mul_one]
      have hmulK : ∀ j : Fin d, (K : ℝ) * ((x - xGrid K τ) j) = featureU K τ x j := by
        intro j
        simp only [Pi.sub_apply, xGrid, featureU]
        field_simp
      have hKj : ∀ j : Fin d,
          (K : ℝ) ^ (α j) * ((x - xGrid K τ) j) ^ (α j) = featureU K τ x j ^ (α j) := by
        intro j
        rw [← mul_pow, hmulK j]
      have hmiPow : (K : ℝ) ^ (miSum α) * miPow (x - xGrid K τ) α =
          ∏ j : Fin d, featureU K τ x j ^ (α j) := by
        have hKsum : (∏ j : Fin d, (K : ℝ) ^ (α j)) = (K : ℝ) ^ (miSum α) := by
          rw [Finset.prod_pow_eq_pow_sum, miSum]
        have hmi : miPow (x - xGrid K τ) α = ∏ j : Fin d, ((x - xGrid K τ) j) ^ (α j) := rfl
        rw [hmi, ← hKsum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun j _ => hKj j)
      have hsum2 : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
            (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
              ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) =
          (∏ j : Fin d, featureH K τ x j) *
            ∏ j : {j : Fin d // 1 ≤ α j},
              (featureV0 K τ x j.1 ^ (α j.1) + (-1 : ℝ) ^ (α j.1) *
                featureV1 K τ x j.1 ^ (α j.1)) := by
        have h1 : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) =
            ∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              ((∏ j : Fin d, featureH K τ x j) *
                ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                  ∏ j : {j : Fin d // 1 ≤ α j},
                    (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1))) :=
          Finset.sum_congr rfl (fun eps _ => by rw [hprod eps]; ring)
        rw [h1, ← Finset.mul_sum]
        congr 1
        have h2 : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                ∏ j : {j : Fin d // 1 ≤ α j},
                  (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1))) =
            ∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              ∏ j : {j : Fin d // 1 ≤ α j},
                ((-1 : ℝ) ^ (α j.1 * (eps j).val) *
                  (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1)) :=
          Finset.sum_congr rfl (fun eps _ => hsplit eps)
        rw [h2]
        have h3 : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              ∏ j : {j : Fin d // 1 ≤ α j},
                ((-1 : ℝ) ^ (α j.1 * (eps j).val) *
                  (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1))) =
            ∏ j : {j : Fin d // 1 ≤ α j},
              ∑ e : Fin 2, ((-1 : ℝ) ^ (α j.1 * e.val) *
                (if e = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1)) :=
          (Finset.prod_univ_sum (fun (_ : {j : Fin d // 1 ≤ α j}) => (Finset.univ : Finset (Fin 2)))
            (fun (j : {j : Fin d // 1 ≤ α j}) (e : Fin 2) => (-1 : ℝ) ^ (α j.1 * e.val) *
              (if e = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ^ (α j.1))).symm
        rw [h3]
        exact Finset.prod_congr rfl (fun j _ => hinner j)
      have hKP : (K : ℝ) ^ (miSum α) * Psi K τ x * miPow (x - xGrid K τ) α =
          (∏ j : Fin d, featureH K τ x j) * ∏ j : Fin d, featureU K τ x j ^ (α j) := by
        calc (K : ℝ) ^ (miSum α) * Psi K τ x * miPow (x - xGrid K τ) α
            = Psi K τ x * ((K : ℝ) ^ (miSum α) * miPow (x - xGrid K τ) α) := by ring
          _ = (∏ j : Fin d, featureH K τ x j) * ∏ j : Fin d, featureU K τ x j ^ (α j) := by
              rw [hPsiprod, hmiPow]
      rw [hsum2, hKP]
      calc (∏ j : Fin d, featureH K τ x j) *
            (∏ j : {j : Fin d // 1 ≤ α j},
              (featureV0 K τ x j.1 ^ (α j.1) + (-1 : ℝ) ^ (α j.1) *
                featureV1 K τ x j.1 ^ (α j.1)))
          = (∏ j : Fin d, featureH K τ x j) *
            (∏ j : Fin d, (if h : 1 ≤ α j then
              (featureV0 K τ x j ^ (α j) + (-1 : ℝ) ^ (α j) * featureV1 K τ x j ^ (α j))
              else 1)) := by
              rw [hsub (fun j : {j : Fin d // 1 ≤ α j} => (featureV0 K τ x j.1 ^ (α j.1) +
                (-1 : ℝ) ^ (α j.1) * featureV1 K τ x j.1 ^ (α j.1)))]
        _ = ∏ j : Fin d, (featureH K τ x j * (if h : 1 ≤ α j then
              (featureV0 K τ x j ^ (α j) + (-1 : ℝ) ^ (α j) * featureV1 K τ x j ^ (α j))
              else 1)) := (Finset.prod_mul_distrib).symm
        _ = ∏ j : Fin d, (featureH K τ x j * featureU K τ x j ^ (α j)) :=
              Finset.prod_congr rfl (fun j _ => hh j)
        _ = (∏ j : Fin d, featureH K τ x j) * ∏ j : Fin d, featureU K τ x j ^ (α j) :=
              Finset.prod_mul_distrib
    have hmix : F x - a * Psi K τ x * miPow (x - xGrid K τ) α
        = a * (1 / (K : ℝ)) ^ (miSum α) *
            (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
                  ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k))) := by
      have hsplit : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
            (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
              phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)))
          = (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
                  ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)))
            + (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun eps _ => by ring)
      rw [hF x, hsplit, hkey]
      have hinv : (1 / (K : ℝ)) ^ (miSum α) * (K : ℝ) ^ (miSum α) = 1 := by
        rw [← mul_pow, one_div, inv_mul_cancel₀ hKne, one_pow]
      linear_combination (a * (Psi K τ x * miPow (x - xGrid K τ) α)) * hinv
    have hbound : |∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
            (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
              ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k))|
        ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
      have hterm : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          |phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
            ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)|
            ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) :=
        fun eps => hphi_err _ (hrange eps x hx)
      have hne : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
            ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) ≠ 0 →
          (∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) ≠ 0 := by
        intro eps h hp
        apply h
        obtain ⟨k, _, hk⟩ := (Finset.prod_eq_zero_iff (f := fun k : Fin (d + u) =>
          featureVec K α τ u eps x (e.symm k)) (s := Finset.univ)).mp hp
        rw [hphi_zero _ (hrange eps x hx) ⟨k, hk⟩, hp, sub_zero]
      have hj0 : ∀ j : {j : Fin d // 1 ≤ α j}, (0 : ℕ) < α j.1 :=
        fun j => lt_of_lt_of_le Nat.zero_lt_one j.2
      have hval : ∀ (eps : ({j : Fin d // 1 ≤ α j} → Fin 2)) (j : {j : Fin d // 1 ≤ α j}),
          featureVec K α τ u eps x (Sum.inr (Sum.inl ⟨j.1, ⟨0, hj0 j⟩⟩)) =
            (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) := by
        intro eps j
        simp only [featureVec]
        rw [dif_pos j.2]
      have hfac : ∀ (eps : ({j : Fin d // 1 ≤ α j} → Fin 2)) (j : {j : Fin d // 1 ≤ α j}),
          (∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) ≠ 0 →
          (if eps j = 0 then featureV0 K τ x j.1 else featureV1 K τ x j.1) ≠ 0 := by
        intro eps j hp
        rw [← hval eps j]
        intro hz
        refine hp ((Finset.prod_eq_zero_iff (f := fun k : Fin (d + u) =>
          featureVec K α τ u eps x (e.symm k)) (s := Finset.univ)).mpr
            ⟨e (Sum.inr (Sum.inl ⟨j.1, ⟨0, hj0 j⟩⟩)), Finset.mem_univ _, ?_⟩)
        show featureVec K α τ u eps x (e.symm (e (Sum.inr (Sum.inl ⟨j.1, ⟨0, hj0 j⟩⟩)))) = 0
        rw [Equiv.symm_apply_apply]
        exact hz
      have hval2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
        intro b
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      have huniq : ∀ eps eps' : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
            ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) ≠ 0 →
          (phi (fun k : Fin (d + u) => featureVec K α τ u eps' x (e.symm k)) -
            ∏ k : Fin (d + u), featureVec K α τ u eps' x (e.symm k)) ≠ 0 →
          eps = eps' := by
        intro eps eps' h h'
        have hp := hne eps h
        have hp' := hne eps' h'
        funext j
        have c := hfac eps j hp
        have c' := hfac eps' j hp'
        rcases hval2 (eps j) with h0 | h0 <;> rcases hval2 (eps' j) with h1 | h1
        · rw [h0, h1]
        · exfalso
          have hv0 : featureV0 K τ x j.1 ≠ 0 := by simpa [h0] using c
          have hv1 : featureV1 K τ x j.1 ≠ 0 := by simpa [h1] using c'
          exact absurd (hV0V1 j.1) (mul_ne_zero hv0 hv1)
        · exfalso
          have hv0 : featureV0 K τ x j.1 ≠ 0 := by simpa [h1] using c'
          have hv1 : featureV1 K τ x j.1 ≠ 0 := by simpa [h0] using c
          exact absurd (hV0V1 j.1) (mul_ne_zero hv0 hv1)
        · rw [h0, h1]
      by_cases hex : ∃ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
            ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) ≠ 0
      · obtain ⟨eps₀, h₀⟩ := hex
        have hsingle : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2), eps ≠ eps₀ →
            (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
              (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
                ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k)) = 0 := by
          intro eps hne'
          have hz : phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
              ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k) = 0 := by
            by_contra hc
            exact hne' (huniq eps eps₀ hc h₀)
          rw [hz, mul_zero]
        rw [Finset.sum_eq_single eps₀ (fun b _ hb => hsingle b hb)
          (fun h => absurd (Finset.mem_univ eps₀) h)]
        rw [abs_mul]
        have hc1 : |(-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps₀ j).val)| = 1 := by
          rw [abs_pow, abs_neg, abs_one]
          simp
        rw [hc1, one_mul]
        exact hterm eps₀
      · push_neg at hex
        have hz : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
            (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
              (phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) -
                ∏ k : Fin (d + u), featureVec K α τ u eps x (e.symm k))) = 0 := by
          apply Finset.sum_eq_zero
          intro eps _
          rw [hex eps, mul_zero]
        rw [hz, abs_zero]
        positivity
    rw [hmix]
    have hh : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum α) :=
      pow_nonneg (div_nonneg zero_le_one (le_of_lt hKpos)) _
    rw [abs_mul, abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left hbound (mul_nonneg (abs_nonneg a) hh)
  · intro hPsi
    have hzero : ∏ j : Fin d, featureH K τ x j = 0 := by
      rw [← hPsiprod]
      exact hPsi
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hzero
    have hz : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
        phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)) = 0 := by
      intro eps
      refine hphi_zero _ (hrange eps x hx) ⟨e (Sum.inl j), ?_⟩
      show featureVec K α τ u eps x (e.symm (e (Sum.inl j))) = 0
      rw [Equiv.symm_apply_apply]
      exact hj
    rw [hF x]
    have hsum : (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
        (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
          phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))) = 0 := by
      apply Finset.sum_eq_zero
      intro eps _
      rw [hz eps, mul_zero]
    rw [hsum, mul_zero]
  /- @proof-region region.target-node.session.22b1c8af26177f34 end -/

end Statlib.Imported

