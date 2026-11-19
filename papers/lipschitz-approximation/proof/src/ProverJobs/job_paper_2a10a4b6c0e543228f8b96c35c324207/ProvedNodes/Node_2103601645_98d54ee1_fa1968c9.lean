import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1291357368_c290945d_68f17dc3
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1880288378_20415929_496a7ec6
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_360742761_504aff26_057ce99b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_1a93333bc93e46888abb

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_2103601645_98d54ee1 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (kappa : ℝ) (hkappa : 0 < kappa)
    (hkappa_lt : kappa < zetaExp d s),
    ∃ C : ℝ, 0 < C ∧
      ∀ (J : ℕ), 1 ≤ J → ∀ (f : (Fin d → ℝ) → ℝ),
        (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
          (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
            ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
          (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
            ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
              |mixedPartial d w f x - mixedPartial d w f y| ≤
                (1 : ℝ) * Real.rpow (euclidNorm (x - y)) (s - (smoothOrder s : ℝ)))) →
        (((∀ (A : Finset (Fin d)) (lev : Fin d → ℕ), A.Nonempty →
              (A.card = 1 →
                ∀ k : Fin d, k ∈ A →
                  dEnvelope d A lev f ≤ 2 * (hScale (lev k)) ^ 2) ∧
              (2 ≤ A.card → ∀ q : Fin d, q ∈ A →
                dEnvelope d A lev f ≤
                  (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) *
                    ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s))) ∧
          (∀ (A : Finset (Fin d)) (lev : Fin d → ℕ), A.Nonempty →
            dEnvelope d A lev f / cLambda d A lev kappa ≤
              (2 : ℝ) ^ d *
                ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa))) ∧
          (Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} =>
              dEnvelope d p.1.1 p.1.2 f) ∧
            (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
                p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
              dEnvelope d p.1.1 p.1.2 f) ≤ C) ∧
          (Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} =>
              cLambda d p.1.1 p.1.2 kappa) ∧
            (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
                p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
              cLambda d p.1.1 p.1.2 kappa) ≤ C) ∧
          (∀ (eps : (k : Fin d) → Fin 2), |f (epsVal eps)| ≤ 1) ∧
          (∀ (e : Fin 2) (t : ℝ),
            t ∈ Set.Icc (0 : ℝ) 1 → rhoEndpoint e t ∈ Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.861e92b1aa44cbf5 begin -/
  intro d hd s hs kappa hkappa_pos hkappa_lt
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have h : (0 : ℕ) < d := by omega
    exact_mod_cast h
  have hqpos : 0 < (s - (d : ℝ) / 2 - 1) / (d : ℝ) := by
    apply div_pos
    · linarith
    · exact hdpos
  have hzpos : 0 < zetaExp d s := by
    rw [zetaExp]
    have h := lt_min (show (0 : ℝ) < 1 / 2 by norm_num) hqpos
    linarith
  have hzle : zetaExp d s ≤ 1 / 4 := by
    rw [zetaExp]
    have h := min_le_left (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))
    linarith
  have hkpos : 0 < kappa := hkappa_pos
  have hklt : kappa < zetaExp d s := hkappa_lt
  have hηs : 0 < 1 / 2 + zetaExp d s - kappa := by linarith
  obtain ⟨C, hCpos, ⟨hsumF, hbF⟩, ⟨hsumC, hbC⟩⟩ :=
    statopia_math_node_1880288378_20415929 d hd s hs kappa hkpos
  refine ⟨C, hCpos, ?_⟩
  intro J hJ f hf
  refine ⟨⟨?_, ?_⟩, ⟨hsumF J hJ f hf, hbF J hJ f hf⟩,
    ⟨hsumC J hJ f hf, hbC J hJ f hf⟩, ?_, ?_⟩
  · intro A lev hA
    exact ⟨fun hcard k hk =>
        (statopia_math_node_360742761_504aff26 d hd s hs f hf A lev hA).1 hcard k hk,
      fun hcard q hq =>
        (statopia_math_node_360742761_504aff26 d hd s hs f hf A lev hA).2 hcard q hq⟩
  · intro A lev hA
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; nlinarith
    have hsh1 : ∀ l : ℕ, 0 < hScale l := fun l => by
      rw [hScale]
      positivity
    have hsh2 : ∀ l : ℕ, hScale l ≤ 1 := fun l => by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ l := hone l
      have hpos : (0 : ℝ) < hScale l := hsh1 l
      have hprod : hScale l * (2 : ℝ) ^ l = 1 := by
        rw [hScale]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hp hpos.le, hprod]
    have hrpos : ∀ (l : ℕ) (e : ℝ), 0 < Real.rpow (hScale l) e :=
      fun l e => Real.rpow_pos_of_pos (hsh1 l) e
    have hcpos : 0 < cLambda d A lev kappa := by
      rw [cLambda]
      exact Finset.prod_pos (fun k _ => hrpos (lev k) kappa)
    have hη : 0 ≤ 1 / 2 + zetaExp d s - kappa := hηs.le
    have hprodη : (2 : ℝ) ^ d *
        (∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa)) *
          cLambda d A lev kappa =
        (2 : ℝ) ^ d * ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) := by
      rw [cLambda, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hrw : (hScale (lev k)) ^ (1 / 2 + zetaExp d s - kappa) *
            (hScale (lev k)) ^ kappa =
          (hScale (lev k)) ^ ((1 / 2 + zetaExp d s - kappa) + kappa) :=
        (Real.rpow_add_of_nonneg (hsh1 (lev k)).le hη hkpos.le).symm
      rw [show (1 / 2 + zetaExp d s - kappa) + kappa = 1 / 2 + zetaExp d s from by ring] at hrw
      exact hrw
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [hm, pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := hone m
      nlinarith
    have hmain : dEnvelope d A lev f ≤
        ((2 : ℝ) ^ d * ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa)) *
          cLambda d A lev kappa := by
      rw [hprodη]
      by_cases hcard : A.card = 1
      · obtain ⟨k, hkA⟩ := Finset.card_eq_one.mp hcard
        subst hkA
        have hb := (statopia_math_node_360742761_504aff26 d hd s hs f hf {k} lev
          (by simp)).1 (by simp) k (by simp)
        have hprod1 : (∏ x ∈ ({k} : Finset (Fin d)),
            Real.rpow (hScale (lev x)) (1 / 2 + zetaExp d s)) =
            Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) := by simp
        rw [hprod1]
        have hsq : (hScale (lev k)) ^ 2 ≤
            Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) := by
          have hnat : Real.rpow (hScale (lev k)) (2 : ℝ) = (hScale (lev k)) ^ 2 := by
            simpa using Real.rpow_natCast (hScale (lev k)) 2
          rw [← hnat]
          have hsplit : Real.rpow (hScale (lev k)) (2 : ℝ) =
              Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) *
                Real.rpow (hScale (lev k)) (2 - (1 / 2 + zetaExp d s)) := by
            have h := Real.rpow_add_of_nonneg (x := hScale (lev k))
              (y := 1 / 2 + zetaExp d s) (z := 2 - (1 / 2 + zetaExp d s))
              (hsh1 (lev k)).le (by linarith) (by linarith)
            rwa [show (1 / 2 + zetaExp d s) + (2 - (1 / 2 + zetaExp d s)) = 2 from by ring] at h
          rw [hsplit]
          have hsmall : Real.rpow (hScale (lev k)) (2 - (1 / 2 + zetaExp d s)) ≤ 1 :=
            Real.rpow_le_one (hsh1 (lev k)).le (hsh2 (lev k)) (by linarith)
          have hnn : (0 : ℝ) ≤ Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) :=
            (hrpos _ _).le
          linarith [mul_le_mul_of_nonneg_left hsmall hnn]
        have hfin : 2 * (hScale (lev k)) ^ 2 ≤
            (2 : ℝ) ^ d * Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) := by
          have hnn : (0 : ℝ) ≤ Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s) :=
            (hrpos _ _).le
          linarith [mul_le_mul_of_nonneg_right h2d hnn,
            mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith [hb, hfin]
      · have hge2 : 2 ≤ A.card := by
          have hpos : 0 < A.card := Finset.card_pos.mpr hA
          omega
        obtain ⟨q, hq⟩ := hA
        have hb := (statopia_math_node_360742761_504aff26 d hd s hs f hf A lev ⟨q, hq⟩).2 hge2 q hq
        have hmono : Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) ≤
            Real.rpow (hScale (lev q)) (1 / 2 + zetaExp d s) :=
          (Real.antitone_rpow_of_base_le_one (hsh1 (lev q)) (hsh2 (lev q))) (by linarith)
        have hcard_le : A.card ≤ d := by
          have h1 : A.card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_le_card (Finset.subset_univ A)
          simpa using h1
        have h2r : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ d := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - A.card) := hone (d - A.card)
          have hidx : A.card + (d - A.card) = d := by omega
          have hpos : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
          have hmul : (2 : ℝ) ^ A.card * (2 : ℝ) ^ (d - A.card) = (2 : ℝ) ^ d := by
            rw [← pow_add, hidx]
          rw [← hmul]
          nlinarith [h1, hpos]
        have hprodq : (∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s)) =
            Real.rpow (hScale (lev q)) (1 / 2 + zetaExp d s) *
              ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) :=
          (Finset.mul_prod_erase A (fun k => Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s))
            hq).symm
        rw [hprodq]
        have hQ : (0 : ℝ) ≤
            ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) :=
          Finset.prod_nonneg (fun u _ => (hrpos (lev u) _).le)
        have hstep : (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) ≤
            (2 : ℝ) ^ d * Real.rpow (hScale (lev q)) (1 / 2 + zetaExp d s) :=
          mul_le_mul h2r hmono (hrpos _ _).le (by positivity)
        calc dEnvelope d A lev f
            ≤ (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) *
                ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) := hb
          _ ≤ (2 : ℝ) ^ d * Real.rpow (hScale (lev q)) (1 / 2 + zetaExp d s) *
                ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) :=
              mul_le_mul hstep le_rfl hQ (mul_nonneg (by positivity) (hrpos _ _).le)
          _ = (2 : ℝ) ^ d * (Real.rpow (hScale (lev q)) (1 / 2 + zetaExp d s) *
                ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s)) := by
              rw [mul_assoc]
    have hinv : (0 : ℝ) ≤ (cLambda d A lev kappa)⁻¹ := by positivity
    have hdiv : dEnvelope d A lev f / cLambda d A lev kappa ≤
        (2 : ℝ) ^ d *
          ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa) := by
      have h2 : (2 : ℝ) ^ d *
          (∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa)) *
            cLambda d A lev kappa * (cLambda d A lev kappa)⁻¹ =
          (2 : ℝ) ^ d *
            ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa) := by
        rw [mul_assoc, mul_inv_cancel₀ hcpos.ne', mul_one]
      rw [div_eq_mul_inv]
      calc dEnvelope d A lev f * (cLambda d A lev kappa)⁻¹
          ≤ ((2 : ℝ) ^ d *
              ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa)) *
                cLambda d A lev kappa * (cLambda d A lev kappa)⁻¹ :=
            mul_le_mul_of_nonneg_right hmain hinv
        _ = (2 : ℝ) ^ d *
              ∏ k ∈ A, Real.rpow (hScale (lev k)) (1 / 2 + zetaExp d s - kappa) := h2
    exact hdiv
  · intro eps
    have hcube : epsVal eps ∈ unitCube d := by
      have h0 : ∀ k : Fin d, (0 : ℝ) ≤ epsVal eps k := fun k => by
        simp only [epsVal]
        positivity
      have h1 : ∀ k : Fin d, epsVal eps k ≤ 1 := fun k => by
        have h2 : (eps k : ℕ) < 2 := (eps k).isLt
        have h3 : (eps k : ℕ) ≤ 1 := by omega
        have h4 : ((eps k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h3
        simpa [epsVal] using h4
      exact ⟨h0, h1⟩
    have hgen : ∀ l : List (Fin d), l.flatMap (fun _ => ([] : List (Fin d))) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        show (fun _ => ([] : List (Fin d))) a ++ t.flatMap (fun _ => ([] : List (Fin d))) = []
        rw [ih]
        simp
    have e1 : multiIndexList (fun _ : Fin d => 0) = [] := by
      have h := hgen (List.finRange d)
      simpa [multiIndexList] using h
    have hzero : mixedPartial d (fun _ => 0) f (epsVal eps) = f (epsVal eps) := by
      unfold mixedPartial
      rw [e1]
      simp
    have hb := hf.2.1 (fun _ => 0) (by simp) (epsVal eps) hcube
    rw [hzero] at hb
    exact hb
  · intro e t ht
    obtain ⟨ht0, ht1⟩ := ht
    unfold rhoEndpoint
    by_cases h : (e : ℕ) = 0
    · rw [if_pos h]
      exact ⟨by linarith, by linarith⟩
    · rw [if_neg h]
      exact ⟨ht0, ht1⟩
  /- @proof-region region.target-node.session.861e92b1aa44cbf5 end -/

end

end Statlib.Imported

