import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_1075428173_a6f7e454_b9b250e0
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_1385275780_6970195d_e159cfcd
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4045f6dde9b94a2fa07f

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7


open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem taylor_decomposition_multiindex_d_44aecf69 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma)
    (W U V : Ω → Fin d → ℝ)
    (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    (ell r : ℕ)
    (hVmom : 1 ≤ r → Integrable (fun ω => lpNorm 2 (V ω) ^ r) mu)
    (hUmom : 1 ≤ r → Integrable (fun ω => lpNorm 2 (U ω) ^ r) mu)
    (delta : (Fin d → ℕ) → ℝ),
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
      fun α x =>
        (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
          ∑ u : Fin (∑ j : Fin d, α j) → Fin d,
            if (∀ j : Fin d,
                  (Finset.univ.filter
                    (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
            then (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p eta sigma) x)
              (fun k => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))
            else 0;
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ)
        (u : Fin (∑ j : Fin d, α j) → Fin d),
        (∀ j : Fin d,
          (Finset.univ.filter
            (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j) →
        D α x =
          (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p eta sigma) x)
            (fun k => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))) ∧
    ∃ ThetaV ThetaU : Ω → ℝ,
      Measurable ThetaV ∧ Measurable ThetaU ∧
      (∀ᵐ ω ∂mu,
        0 ≤ ThetaV ω ∧ ThetaV ω ≤ 1 ∧
        0 ≤ ThetaU ω ∧ ThetaU ω ≤ 1 ∧
        multiSum ell (fun α =>
          (delta α / multiFact α) *
            (D α (W ω + V ω) - D α (W ω + U ω))) =
        (∑ k ∈ Finset.Icc 1 r,
          multiSum k (fun ν =>
            multiSum ell (fun α =>
              (delta α / (multiFact α * multiFact ν)) *
                D (fun j => α j + ν j) (W ω) *
                (multiMono ν (V ω) - multiMono ν (U ω))))) +
        multiSum r (fun ν =>
          multiSum ell (fun α =>
            (delta α / multiFact α) *
              (multiMono ν (V ω) / multiFact ν) *
              (D (fun j => α j + ν j) (W ω + ThetaV ω • V ω) -
                D (fun j => α j + ν j) (W ω)))) -
        multiSum r (fun ν =>
          multiSum ell (fun α =>
            (delta α / multiFact α) *
              (multiMono ν (U ω) / multiFact ν) *
              (D (fun j => α j + ν j) (W ω + ThetaU ω • U ω) -
                D (fun j => α j + ν j) (W ω)))) ∧
        (r = 0 → ThetaV ω = 1 ∧ ThetaU ω = 1)) := by
  /- @proof-region region.target-node.session.5450a4dce4456e3d begin -/
  intro Ω _ mu _ d hd A hA p hp eta sigma heta hsigma W U V hW hU hV ell r hVmom hUmom delta
  dsimp only
  have hpaper := PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7 d hd A hA p hp eta sigma heta hsigma
  have hfeq : fSmooth A p eta sigma =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p eta sigma := by
    unfold fSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
    congr 1 with x
    unfold gSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    congr 1 with z
    unfold distSet PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
    unfold strictEnlarge PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
    simp only [max_comm]
    try rfl
  have hcont : ContDiff ℝ ⊤ (fSmooth A p eta sigma) := by
    rw [hfeq]
    exact hpaper.1
  have hsingle : ∀ i : Fin d,
      (Pi.single i (1 : ℝ) : Fin d → ℝ) = fun j => if j = i then 1 else 0 := by
    intro i
    ext j
    by_cases h : j = i <;> simp [Pi.single, Function.update, h]
  constructor
  · intro α x u hu
    simp only [hsingle]
    simpa using
      normalized_coordinate_iterated_deriv_eq_a6f7e454 d (fSmooth A p eta sigma) hcont
        α (∑ j : Fin d, α j) rfl x u hu
  · let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
      (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
        ∑ u : Fin (∑ j : Fin d, α j) → Fin d,
          if (∀ j : Fin d,
                (Finset.univ.filter
                  (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
          then (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p eta sigma) x)
            (fun k => fun j => if j = u k then (1 : ℝ) else 0)
          else 0
    let phi : (Fin d → ℝ) → ℝ := fun x =>
      multiSum ell (fun α => (delta α / multiFact α) * D α x)
    have hFbound : ∀ N : ℕ, ∃ M : ℝ, ∀ (x : Fin d → ℝ) (u : Fin N → Fin d),
        |(iteratedFDeriv ℝ N (fSmooth A p eta sigma) x)
          (fun k : Fin N => fun j : Fin d => if j = u k then (1 : ℝ) else 0)| ≤ M := by
      intro N
      have hcoord : ∀ (j : Fin d) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g x =
            fderiv ℝ g x (Pi.single j (1 : ℝ)) := by
        intro j g x
        unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
        rfl
      have hcomm : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ ⊤ g)
          (j : Fin d) (x : Fin d → ℝ) (v : Fin n → Fin d),
          (iteratedFDeriv ℝ n (fun y => fderiv ℝ g y) x)
              (fun k => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) (Pi.single j (1 : ℝ)) =
            (iteratedFDeriv ℝ n (fun y => fderiv ℝ g y (Pi.single j (1 : ℝ))) x)
              (fun k => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) := by
        intro n g hg j x v
        let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
        have hfd : ContDiffAt ℝ ⊤ (fun y => fderiv ℝ g y) x := by
          exact hg.contDiffAt.fderiv_right (by simp)
        have h := ContinuousLinearMap.iteratedFDeriv_comp_left
          (𝕜 := ℝ) (n := ⊤) (f := fun y => fderiv ℝ g y) (x := x) ev hfd
          (i := n) (le_top : (n : WithTop ℕ∞) ≤ ⊤)
        have h' := congrArg
          (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ =>
            L (fun k => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ))) h
        simpa [ev] using h'.symm
      have hiterList : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g → ∀ x : Fin d → ℝ,
          ∃ v : Fin L.length → Fin d,
            (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin L.length => v k = j)).card = L.count j) ∧
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g x =
              (iteratedFDeriv ℝ L.length g x)
                (fun k : Fin L.length => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) := by
        intro L
        induction L with
        | nil =>
            intro g hg x
            refine ⟨Fin.elim0, ?_, ?_⟩
            · intro j
              simp
            · simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv]
        | cons j rest ih =>
            intro g hg x
            have hcoordj : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g =
                fun y => fderiv ℝ g y (Pi.single j (1 : ℝ)) := by
              funext y
              exact hcoord j g y
            have hfderiv : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right (by simp)
            have hcoord_smooth : ContDiff ℝ ⊤
                (fun y => fderiv ℝ g y (Pi.single j (1 : ℝ))) := by
              exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp hfderiv
            obtain ⟨v, hvcount, hv⟩ := ih (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
              (by rw [hcoordj]; exact hcoord_smooth) x
            refine ⟨Fin.snoc (α := fun _ => Fin d) v j, ?_, ?_⟩
            · intro i
              rw [List.count_cons, ← hvcount i]
              rw [Finset.card_filter]
              calc
                (∑ k : Fin (rest.length + 1),
                    if Fin.snoc (α := fun _ => Fin d) v j k = i then (1 : ℕ) else 0)
                    = (∑ k : Fin rest.length,
                        if Fin.snoc (α := fun _ => Fin d) v j (Fin.castSucc k) = i then (1 : ℕ) else 0) +
                      (if Fin.snoc (α := fun _ => Fin d) v j (Fin.last rest.length) = i then (1 : ℕ) else 0) :=
                    Fin.sum_univ_castSucc _
                _ = (∑ k : Fin rest.length,
                        if Fin.snoc (α := fun _ => Fin d) v j (Fin.castSucc k) = i then (1 : ℕ) else 0) +
                      (if j = i then (1 : ℕ) else 0) := by
                    simp [Fin.snoc]
                _ = (∑ k : Fin rest.length, if v k = i then (1 : ℕ) else 0) +
                      (if j = i then (1 : ℕ) else 0) := by
                    simp [Fin.snoc]
                _ = (Finset.univ.filter (fun k : Fin rest.length => v k = i)).card +
                      (if j = i then (1 : ℕ) else 0) := by
                    rw [Finset.card_filter]
                _ = (Finset.univ.filter (fun k : Fin rest.length => v k = i)).card +
                      (if (j == i) = true then (1 : ℕ) else 0) := by
                    simp [beq_iff_eq]
            · change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv rest (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) x = _
              rw [hv, hcoordj]
              let vec : Fin (rest.length + 1) → (Fin d → ℝ) :=
                fun k => (Pi.single ((Fin.snoc (α := fun _ => Fin d) v j) k) (1 : ℝ) : Fin d → ℝ)
              change (iteratedFDeriv ℝ rest.length (fun y => fderiv ℝ g y (Pi.single j (1 : ℝ))) x)
                  (fun k : Fin rest.length => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) =
                (iteratedFDeriv ℝ (rest.length + 1) g x) vec
              rw [iteratedFDeriv_succ_apply_right]
              have hinit : Fin.init vec = (fun k : Fin rest.length =>
                  (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) := by
                funext k
                simp [vec, Fin.init]
              have hlast : vec (Fin.last rest.length) = (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
                simp [vec]
              rw [hinit, hlast]
              exact (hcomm rest.length g hg j x v).symm
      have hwordLen : ∀ α : Fin d → ℕ,
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length =
            ∑ j : Fin d, α j := by
        intro α
        simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord]
        exact (Fin.sum_univ_def α).symm
      have hwordCount : ∀ (α : Fin d → ℕ) (i : Fin d),
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).count i =
            α i := by
        intro α i
        unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
        rw [List.count_flatMap]
        change (List.map (fun j : Fin d => List.count i (List.replicate (α j) j)) (List.finRange d)).sum = α i
        simp only [List.count_replicate]
        rw [← Fin.sum_univ_def (fun j : Fin d => if (j == i) = true then α j else 0)]
        simp [beq_iff_eq]
      have horder : ∀ α : Fin d → ℕ,
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
            ∑ j : Fin d, α j := by
        intro α
        rfl
      have hfactDef : ∀ α : Fin d → ℕ,
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α =
            multiFact α := by
        intro α
        unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact multiFact
        rfl
      have hfactLe : ∀ α : Fin d → ℕ,
          multiFact α ≤ (Nat.factorial (∑ j : Fin d, α j) : ℝ) := by
        intro α
        have hdvd : (∏ j : Fin d, Nat.factorial (α j)) ∣ Nat.factorial (∑ j : Fin d, α j) :=
          Nat.prod_factorial_dvd_factorial_sum Finset.univ α
        have hle : (∏ j : Fin d, Nat.factorial (α j)) ≤ Nat.factorial (∑ j : Fin d, α j) :=
          Nat.le_of_dvd (Nat.factorial_pos _) hdvd
        unfold multiFact
        exact_mod_cast hle
      have hcard : ∀ (u : Fin N → Fin d),
          ∑ j : Fin d, (Finset.univ.filter (fun k : Fin N => u k = j)).card = N := by
        intro u
        simpa using (Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ) (t := Finset.univ) (f := u)
          (fun k _ => Finset.mem_univ (u k))).symm
      refine ⟨(sigma ^ N)⁻¹ * Real.sqrt (Nat.factorial N : ℝ), ?_⟩
      intro x u
      let α : Fin d → ℕ := fun j => (Finset.univ.filter (fun k : Fin N => u k = j)).card
      have hu : ∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin N => u k = j)).card = α j := fun j => rfl
      have hsumα : (∑ j : Fin d, α j) = N := hcard u
      obtain ⟨v, hvcountL, hviter⟩ :=
        hiterList (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
          (fSmooth A p eta sigma) hcont x
      have hviter' : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
            (fSmooth A p eta sigma) x =
          (iteratedFDeriv ℝ
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length
            (fSmooth A p eta sigma) x)
            (fun k => fun j : Fin d => if j = v k then (1 : ℝ) else 0) := by
        simpa [hsingle] using hviter
      have hvcount : ∀ j : Fin d,
          (Finset.univ.filter
            (fun k : Fin (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length =>
              v k = j)).card = α j := by
        intro j
        rw [hvcountL j, hwordCount α j]
      have hlen : (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length = N :=
        (hwordLen α).trans hsumα
      let v' : Fin N → Fin d := fun k => v (Fin.cast hlen.symm k)
      have hvcount' : ∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin N => v' k = j)).card = α j := by
        intro j
        rw [← hvcount j]
        refine Finset.card_bij
          (fun (k : Fin N) (_ : k ∈ Finset.univ.filter (fun k : Fin N => v' k = j)) =>
            Fin.cast hlen.symm k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          simpa [v'] using hk
        · intro k₁ _ k₂ _ heq
          have h' := congrArg (Fin.cast hlen) heq
          simpa using h'
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨Fin.cast hlen b, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, v']
            simpa using hb
          · simp
      have huNorm := normalized_coordinate_iterated_deriv_eq_a6f7e454 d (fSmooth A p eta sigma) hcont
        α N hsumα.symm x u hu
      have hvNorm := normalized_coordinate_iterated_deriv_eq_a6f7e454 d (fSmooth A p eta sigma) hcont
        α N hsumα.symm x v' hvcount'
      have hcastIter : ∀ {n m : ℕ} (h : n = m) (v0 : Fin n → Fin d),
          (iteratedFDeriv ℝ m (fSmooth A p eta sigma) x)
              (fun k : Fin m => fun j : Fin d => if j = v0 (Fin.cast h.symm k) then (1 : ℝ) else 0) =
            (iteratedFDeriv ℝ n (fSmooth A p eta sigma) x)
              (fun k : Fin n => fun j : Fin d => if j = v0 k then (1 : ℝ) else 0) := by
        intro n m h v0
        cases h
        rfl
      have hcast_v : (iteratedFDeriv ℝ N (fSmooth A p eta sigma) x)
            (fun k => fun j : Fin d => if j = v' k then (1 : ℝ) else 0) =
          (iteratedFDeriv ℝ
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length
            (fSmooth A p eta sigma) x)
            (fun k => fun j : Fin d => if j = v k then (1 : ℝ) else 0) := by
        simpa [v'] using hcastIter hlen v
      have hderiv_paper :
          (iteratedFDeriv ℝ N (fSmooth A p eta sigma) x)
              (fun k => fun j : Fin d => if j = u k then (1 : ℝ) else 0) =
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
              (fSmooth A p eta sigma) x := by
        unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
        exact (huNorm.symm.trans hvNorm).trans (hcast_v.trans hviter'.symm)
      have hpaperBound := hpaper.2.2.1 α x
      rw [← hfeq] at hpaperBound
      have hord : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α = N :=
        (horder α).trans hsumα
      have hsqrtLe : Real.sqrt (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α) ≤
          Real.sqrt (Nat.factorial N : ℝ) := by
        rw [hfactDef α]
        exact Real.sqrt_le_sqrt (by simpa [hsumα] using hfactLe α)
      have hpaperBound' : |PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
            (fSmooth A p eta sigma) x| ≤
          (sigma ^ N)⁻¹ * Real.sqrt (Nat.factorial N : ℝ) := by
        refine hpaperBound.trans ?_
        rw [hord]
        exact mul_le_mul_of_nonneg_left hsqrtLe (by positivity)
      calc
        |(iteratedFDeriv ℝ N (fSmooth A p eta sigma) x)
            (fun k : Fin N => fun j : Fin d => if j = u k then (1 : ℝ) else 0)| =
          |PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
            (fSmooth A p eta sigma) x| := by rw [hderiv_paper]
        _ ≤ (sigma ^ N)⁻¹ * Real.sqrt (Nat.factorial N : ℝ) := hpaperBound'
    have hphi := phi_derivatives_and_bounds_from_smooth_f_6970195d
      d (fSmooth A p eta sigma) hcont hFbound ell delta
    have hphiC : ContDiff ℝ (r : WithTop ℕ∞) phi := hphi.1.of_le le_top
    have hphibound : ∀ m : ℕ, m ≤ r → ∃ M : ℝ, ∀ (x : Fin d → ℝ) (t : Fin m → Fin d),
        |(iteratedFDeriv ℝ m phi x)
          (fun j : Fin m => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))| ≤ M := by
      intro m _
      obtain ⟨B, hB⟩ := hphi.2.1 m
      refine ⟨B, fun x t => ?_⟩
      simp only [hsingle]
      exact hB x t
    have hTV := ext_aliprantis_and_border_2006_theorem_18_18_4e38c0b2
      mu d r W V hW hV phi hphiC hphibound hVmom
    have hTU := ext_aliprantis_and_border_2006_theorem_18_18_4e38c0b2
      mu d r W U hW hU phi hphiC hphibound hUmom
    have hphi_sub : ∀ x y : Fin d → ℝ,
        multiSum ell (fun α => (delta α / multiFact α) * (D α x - D α y)) =
          phi x - phi y := by
      intro x y
      simp only [phi, multiSum, mul_sub]
      rw [← Finset.sum_sub_distrib]
      congr 1
      ext α
      split_ifs <;> ring
    have hmultiSum_zero : ∀ f : (Fin d → ℕ) → ℝ,
        multiSum 0 f = f (fun _ => 0) := by
      intro f
      simp [multiSum]
    have hsnocCount : ∀ {n : ℕ} (v : Fin n → Fin d) (j i : Fin d),
        (Finset.univ.filter (fun k : Fin (n + 1) =>
            (Fin.snoc (α := fun _ => Fin d) v j) k = i)).card =
          (Finset.univ.filter (fun k : Fin n => v k = i)).card +
            (if (j == i) = true then 1 else 0) := by
      intro n v j i
      rw [Finset.card_filter]
      calc
        (∑ k : Fin (n + 1),
            if Fin.snoc (α := fun _ => Fin d) v j k = i then (1 : ℕ) else 0)
            = (∑ k : Fin n,
                if Fin.snoc (α := fun _ => Fin d) v j (Fin.castSucc k) = i then (1 : ℕ) else 0) +
              (if Fin.snoc (α := fun _ => Fin d) v j (Fin.last n) = i then (1 : ℕ) else 0) :=
                Fin.sum_univ_castSucc _
        _ = (∑ k : Fin n, if v k = i then (1 : ℕ) else 0) +
              (if j = i then (1 : ℕ) else 0) := by
              simp [Fin.snoc]
        _ = (∑ k : Fin n, if v k = i then (1 : ℕ) else 0) +
              (if (j == i) = true then (1 : ℕ) else 0) := by
              simp [beq_iff_eq]
        _ = (Finset.univ.filter (fun k : Fin n => v k = i)).card +
              (if (j == i) = true then (1 : ℕ) else 0) := by
              rw [Finset.card_filter]
    have hexists_seq : ∀ (m : ℕ) (ν : Fin d → ℕ), (∑ j : Fin d, ν j) = m →
        ∃ t : Fin m → Fin d,
          ∀ j : Fin d,
            (Finset.univ.filter (fun k : Fin m => t k = j)).card = ν j := by
      intro m
      induction m with
      | zero =>
          intro ν hν
          refine ⟨Fin.elim0, ?_⟩
          intro j
          have hle : ν j ≤ ∑ i : Fin d, ν i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le (ν i)) (Finset.mem_univ j)
          have hνj : ν j = 0 := by omega
          simp [hνj]
      | succ n ih =>
          intro ν hν
          obtain ⟨j, hj⟩ : ∃ j : Fin d, 0 < ν j := by
            by_contra h
            push_neg at h
            have hzero : ∀ i : Fin d, ν i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
            have : (∑ i : Fin d, ν i) = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
            omega
          let ν' : Fin d → ℕ := Function.update ν j (ν j - 1)
          have hν' : (∑ i : Fin d, ν' i) = n := by
            dsimp [ν']
            rw [Finset.sum_update_of_mem (s := Finset.univ) (i := j) (Finset.mem_univ j)]
            rw [Finset.sdiff_singleton_eq_erase]
            have hdecomp := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ j)
            omega
          obtain ⟨t', ht'⟩ := ih ν' hν'
          refine ⟨Fin.snoc (α := fun _ => Fin d) t' j, ?_⟩
          intro i
          rw [hsnocCount, ht' i]
          dsimp [ν']
          by_cases hji : j = i
          · subst i
            simp [Function.update, hj]
            omega
          · have hij : i ≠ j := fun h => hji h.symm
            simp [Function.update, hij, hji, beq_iff_eq]
    have hcountSum : ∀ (m : ℕ) (t : Fin m → Fin d),
        (∑ j : Fin d, (Finset.univ.filter (fun k : Fin m => t k = j)).card) = m := by
      intro m t
      simpa using (Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ) (t := Finset.univ) (f := t)
        (fun k _ => Finset.mem_univ (t k))).symm
    have hphi_deriv : ∀ (m : ℕ) (z : Fin d → ℝ) (t : Fin m → Fin d),
        (iteratedFDeriv ℝ m phi z)
            (fun k : Fin m => (Pi.single (t k) (1 : ℝ) : Fin d → ℝ)) =
          multiSum ell (fun α =>
            (delta α / multiFact α) *
              D (fun j : Fin d => α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) z) := by
      intro m z t
      simpa [hsingle] using hphi.2.2 m z t
    have hgroup : ∀ (m : ℕ) (z : Fin d → ℝ) (X : Fin d → ℝ),
        (∑ t : Fin m → Fin d,
          (iteratedFDeriv ℝ m phi z)
              (fun k : Fin m => (Pi.single (t k) (1 : ℝ) : Fin d → ℝ)) *
            (∏ k : Fin m, X (t k)) / (Nat.factorial m : ℝ)) =
          multiSum m (fun ν =>
            multiSum ell (fun α =>
              (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z) *
              multiMono ν X / multiFact ν) := by
      intro m z X
      simp only [hsingle]
      let cf : (Fin m → Fin d) → (Fin d → Fin (m + 1)) := fun t j =>
        ⟨(Finset.univ.filter (fun k : Fin m => t k = j)).card,
          Nat.lt_succ_of_le (by
            simpa using Finset.card_le_card
              (Finset.filter_subset (fun k : Fin m => t k = j) Finset.univ))⟩
      let DT : (Fin m → Fin d) → ℝ := fun t =>
        (iteratedFDeriv ℝ m phi z)
          (fun k : Fin m => fun j : Fin d => if j = t k then (1 : ℝ) else 0)
      let ft : (Fin m → Fin d) → ℝ := fun t =>
        DT t * (∏ k : Fin m, X (t k)) / (Nat.factorial m : ℝ)
      rw [← Finset.sum_fiberwise Finset.univ cf ft]
      rw [multiSum]
      refine Finset.sum_congr rfl ?_
      intro κ _
      by_cases hκ : (∑ j : Fin d, (κ j : ℕ)) = m
      · rw [if_pos hκ]
        let ν : Fin d → ℕ := fun j => (κ j : ℕ)
        obtain ⟨u, hu⟩ := hexists_seq m ν hκ
        have hfiber : Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ) =
            Finset.univ.filter (fun t : Fin m → Fin d =>
              ∀ j : Fin d,
                (Finset.univ.filter (fun k : Fin m => t k = j)).card = ν j) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ht j
            have hcfj := congrFun ht j
            exact congrArg Fin.val hcfj
          · intro ht
            funext j
            apply Fin.ext
            simpa [cf, ν] using ht j
        have hcond :
            (∑ t : Fin m → Fin d,
              if (∀ j : Fin d,
                  (Finset.univ.filter (fun k : Fin m => t k = j)).card = ν j)
              then DT t else 0) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t := by
          rw [← Finset.sum_filter]
          rw [hfiber]
        have hnorm := normalized_coordinate_iterated_deriv_eq_a6f7e454 d phi hphi.1
          ν m hκ.symm z u hu
        have hnorm' : (multiFact ν / (Nat.factorial m : ℝ)) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t) = DT u := by
          rw [← hcond]
          simpa [DT] using hnorm
        have hDTu : DT u =
            multiSum ell (fun α =>
              (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z) := by
          have hder := hphi_deriv m z u
          simp only [hsingle, hu] at hder
          simpa only [DT] using hder
        have hprod : ∀ t : Fin m → Fin d, cf t = κ →
            (∏ k : Fin m, X (t k)) = multiMono ν X := by
          intro t ht
          have hct : ∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin m => t k = j)).card = ν j := by
            intro j
            have hcfj := congrFun ht j
            have hval := congrArg Fin.val hcfj
            simpa [cf, ν] using hval
          have hp := (Finset.prod_fiberwise' (s := Finset.univ) (g := t)
            (f := fun j : Fin d => X j)).symm
          simpa [multiMono, hct] using hp
        have hfac : (Nat.factorial m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_ne_zero m)
        have hmf : multiFact ν ≠ 0 := by
          have hpos : 0 < multiFact ν := by
            unfold multiFact
            positivity
          exact ne_of_gt hpos
        let G := multiSum ell (fun α =>
          (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z)
        let S := ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t
        have hlin : multiFact ν * S = (Nat.factorial m : ℝ) * G := by
          have h := hnorm'
          rw [hDTu] at h
          have h1 : multiFact ν * S =
              ((multiFact ν / (Nat.factorial m : ℝ)) * S) * (Nat.factorial m : ℝ) := by
            field_simp [hfac]
          calc
            multiFact ν * S =
                ((multiFact ν / (Nat.factorial m : ℝ)) * S) * (Nat.factorial m : ℝ) := h1
            _ = G * (Nat.factorial m : ℝ) := by rw [h]
            _ = (Nat.factorial m : ℝ) * G := mul_comm _ _
        have hratio : S / (Nat.factorial m : ℝ) = G / multiFact ν := by
          rw [div_eq_div_iff hfac hmf]
          calc
            S * multiFact ν = multiFact ν * S := mul_comm _ _
            _ = (Nat.factorial m : ℝ) * G := hlin
            _ = G * (Nat.factorial m : ℝ) := mul_comm _ _
        calc
          (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), ft t)
              = ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ),
                  DT t * multiMono ν X / (Nat.factorial m : ℝ) := by
                apply Finset.sum_congr rfl
                intro t ht
                dsimp [ft]
                rw [hprod t (Finset.mem_filter.mp ht).2]
          _ = (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t) *
                multiMono ν X / (Nat.factorial m : ℝ) := by
                rw [← Finset.sum_div, ← Finset.sum_mul]
          _ = multiSum ell (fun α =>
                (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z) *
                multiMono ν X / multiFact ν := by
                rw [show
                  (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t) *
                      multiMono ν X / (Nat.factorial m : ℝ) =
                    ((∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ), DT t) /
                      (Nat.factorial m : ℝ)) * multiMono ν X by ring]
                rw [hratio]
                ring
      · have hempty : Finset.univ.filter (fun t : Fin m → Fin d => cf t = κ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _ hcf
          have hsumEq : (∑ j : Fin d, (κ j : ℕ)) = m := by
            calc
              (∑ j : Fin d, (κ j : ℕ)) =
                  ∑ j : Fin d,
                    (Finset.univ.filter (fun k : Fin m => t k = j)).card := by
                apply Finset.sum_congr rfl
                intro j _
                have hcfj := congrFun hcf j
                simpa [cf] using (congrArg Fin.val hcfj).symm
              _ = m := hcountSum m t
          exact hκ hsumEq
        rw [hempty]
        simp [hκ]
    by_cases hr0 : r = 0
    · obtain ⟨ThetaV, hmeasV, hVone, hVeq⟩ := hTV.2 hr0
      obtain ⟨ThetaU, hmeasU, hUone, hUeq⟩ := hTU.2 hr0
      refine ⟨ThetaV, ThetaU, hmeasV, hmeasU, ?_⟩
      filter_upwards [hVone, hUone, hVeq, hUeq] with ω hVoneω hUoneω hVeqω hUeqω
      refine ⟨by simp [hVoneω], by simp [hVoneω], by simp [hUoneω], by simp [hUoneω], ?_, ?_⟩
      · simp only [hsingle, hr0]
        rw [hphi_sub (W ω + V ω) (W ω + U ω)]
        have hVrem :
            multiSum 0 (fun ν => multiSum ell (fun α =>
              (delta α / multiFact α) *
                (multiMono ν (V ω) / multiFact ν) *
                (D (fun j => α j + ν j) (W ω + ThetaV ω • V ω) -
                  D (fun j => α j + ν j) (W ω)))) =
              phi (W ω + V ω) - phi (W ω) := by
          rw [hmultiSum_zero]
          simpa [multiFact, multiMono, hVoneω] using hphi_sub (W ω + V ω) (W ω)
        have hUrem :
            multiSum 0 (fun ν => multiSum ell (fun α =>
              (delta α / multiFact α) *
                (multiMono ν (U ω) / multiFact ν) *
                (D (fun j => α j + ν j) (W ω + ThetaU ω • U ω) -
                  D (fun j => α j + ν j) (W ω)))) =
              phi (W ω + U ω) - phi (W ω) := by
          rw [hmultiSum_zero]
          simpa [multiFact, multiMono, hUoneω] using hphi_sub (W ω + U ω) (W ω)
        rw [hVrem, hUrem]
        simp
      · intro _
        exact ⟨hVoneω, hUoneω⟩
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      obtain ⟨ThetaV, hmeasV, hV01, hVeq⟩ := hTV.1 hr1
      obtain ⟨ThetaU, hmeasU, hU01, hUeq⟩ := hTU.1 hr1
      refine ⟨ThetaV, ThetaU, hmeasV, hmeasU, ?_⟩
      filter_upwards [hV01, hU01, hVeq, hUeq] with ω hV01ω hU01ω hVeqω hUeqω
      obtain ⟨hV0, hV1⟩ := hV01ω
      obtain ⟨hU0, hU1⟩ := hU01ω
      refine ⟨hV0, hV1, hU0, hU1, ?_, ?_⟩
      · let F : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun m z X =>
          multiSum m (fun ν => multiSum ell (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z) *
            multiMono ν X / multiFact ν)
        have hmSum_con : ∀ (n : ℕ) (f g : (Fin d → ℕ) → ℝ),
            (∀ ν, (∑ j : Fin d, ν j) = n → f ν = g ν) →
            multiSum n f = multiSum n g := by
          intro n f g hfg
          unfold multiSum
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : (∑ j : Fin d, (a j : ℕ)) = n
          · simp [ha, hfg (fun j => (a j : ℕ)) ha]
          · simp [ha]
        have hmSum_sub : ∀ (n : ℕ) (f g : (Fin d → ℕ) → ℝ),
            multiSum n (fun ν => f ν - g ν) = multiSum n f - multiSum n g := by
          intro n f g
          unfold multiSum
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : (∑ j : Fin d, (a j : ℕ)) = n <;> simp [ha]
        have hmSum_mul : ∀ (n : ℕ) (c : ℝ) (f : (Fin d → ℕ) → ℝ),
            multiSum n (fun ν => f ν * c) = multiSum n f * c := by
          intro n c f
          unfold multiSum
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : (∑ j : Fin d, (a j : ℕ)) = n <;> simp [ha]
        have hsum1V :
            (∑ m ∈ Finset.Icc 1 r,
              ∑ t : Fin m → Fin d,
                ((iteratedFDeriv ℝ m phi (W ω))
                    (fun j : Fin m => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)) *
                  (∏ j : Fin m, V ω (t j))) / (Nat.factorial m : ℝ)) =
            ∑ m ∈ Finset.Icc 1 r, F m (W ω) (V ω) := by
          apply Finset.sum_congr rfl
          intro m _
          simpa only [F] using hgroup m (W ω) (V ω)
        have hsum1U :
            (∑ m ∈ Finset.Icc 1 r,
              ∑ t : Fin m → Fin d,
                ((iteratedFDeriv ℝ m phi (W ω))
                    (fun j : Fin m => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)) *
                  (∏ j : Fin m, U ω (t j))) / (Nat.factorial m : ℝ)) =
            ∑ m ∈ Finset.Icc 1 r, F m (W ω) (U ω) := by
          apply Finset.sum_congr rfl
          intro m _
          simpa only [F] using hgroup m (W ω) (U ω)
        have hremVseq :
            (∑ t : Fin r → Fin d,
              (∏ j : Fin r, V ω (t j)) / (Nat.factorial r : ℝ) *
                ((iteratedFDeriv ℝ r phi (W ω + ThetaV ω • V ω))
                    (fun j : Fin r => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)) -
                  (iteratedFDeriv ℝ r phi (W ω))
                    (fun j : Fin r => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)))) =
            F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω) := by
          dsimp only [F]
          rw [← hgroup r (W ω + ThetaV ω • V ω) (V ω),
            ← hgroup r (W ω) (V ω)]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          ring
        have hremUseq :
            (∑ t : Fin r → Fin d,
              (∏ j : Fin r, U ω (t j)) / (Nat.factorial r : ℝ) *
                ((iteratedFDeriv ℝ r phi (W ω + ThetaU ω • U ω))
                    (fun j : Fin r => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)) -
                  (iteratedFDeriv ℝ r phi (W ω))
                    (fun j : Fin r => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)))) =
            F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω) := by
          dsimp only [F]
          rw [← hgroup r (W ω + ThetaU ω • U ω) (U ω),
            ← hgroup r (W ω) (U ω)]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          ring
        have hVt : phi (W ω + V ω) - phi (W ω) =
            (∑ m ∈ Finset.Icc 1 r, F m (W ω) (V ω)) +
              (F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω)) := by
          have h := hVeqω
          rw [hsum1V, hremVseq] at h
          linarith
        have hUt : phi (W ω + U ω) - phi (W ω) =
            (∑ m ∈ Finset.Icc 1 r, F m (W ω) (U ω)) +
              (F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω)) := by
          have h := hUeqω
          rw [hsum1U, hremUseq] at h
          linarith
        have hfirst :
            (∑ m ∈ Finset.Icc 1 r,
              (F m (W ω) (V ω) - F m (W ω) (U ω))) =
            ∑ m ∈ Finset.Icc 1 r,
              multiSum m (fun ν =>
                multiSum ell (fun α =>
                  (delta α / (multiFact α * multiFact ν)) *
                    D (fun j : Fin d => α j + ν j) (W ω) *
                    (multiMono ν (V ω) - multiMono ν (U ω)))) := by
          apply Finset.sum_congr rfl
          intro m _
          dsimp only [F]
          rw [← hmSum_sub m]
          apply hmSum_con m
          intro ν _
          let cV := multiMono ν (V ω)
          let cU := multiMono ν (U ω)
          let Gν := multiSum ell (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) (W ω))
          have hν : Gν * cV / multiFact ν - Gν * cU / multiFact ν =
              Gν * ((cV - cU) / multiFact ν) := by ring
          change Gν * cV / multiFact ν - Gν * cU / multiFact ν =
            multiSum ell (fun α =>
              (delta α / (multiFact α * multiFact ν)) *
                D (fun j : Fin d => α j + ν j) (W ω) * (cV - cU))
          rw [hν]
          rw [← hmSum_mul ell ((cV - cU) / multiFact ν) (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) (W ω))]
          apply hmSum_con ell
          intro α _
          ring
        have hrem_target : ∀ (z₁ z₀ X : Fin d → ℝ),
            F r z₁ X - F r z₀ X =
            multiSum r (fun ν => multiSum ell (fun α =>
              (delta α / multiFact α) * (multiMono ν X / multiFact ν) *
                (D (fun j : Fin d => α j + ν j) z₁ -
                  D (fun j : Fin d => α j + ν j) z₀))) := by
          intro z₁ z₀ X
          dsimp only [F]
          rw [← hmSum_sub r]
          apply hmSum_con r
          intro ν _
          let M := multiMono ν X
          let I₁ := multiSum ell (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₁)
          let I₀ := multiSum ell (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₀)
          have hν : I₁ * M / multiFact ν - I₀ * M / multiFact ν =
              (I₁ - I₀) * (M / multiFact ν) := by ring
          change I₁ * M / multiFact ν - I₀ * M / multiFact ν =
            multiSum ell (fun α =>
              (delta α / multiFact α) * (M / multiFact ν) *
                (D (fun j : Fin d => α j + ν j) z₁ -
                  D (fun j : Fin d => α j + ν j) z₀))
          rw [hν]
          have hI : I₁ - I₀ =
              multiSum ell (fun α =>
                (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₁ -
                (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₀) := by
            rw [← hmSum_sub ell]
          rw [hI]
          rw [← hmSum_mul ell (M / multiFact ν) (fun α =>
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₁ -
            (delta α / multiFact α) * D (fun j : Fin d => α j + ν j) z₀)]
          apply hmSum_con ell
          intro α _
          ring
        have hphiDiff :
            phi (W ω + V ω) - phi (W ω + U ω) =
            (∑ m ∈ Finset.Icc 1 r,
              (F m (W ω) (V ω) - F m (W ω) (U ω))) +
              (F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω)) -
              (F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω)) := by
          calc
            phi (W ω + V ω) - phi (W ω + U ω) =
                (phi (W ω + V ω) - phi (W ω)) -
                  (phi (W ω + U ω) - phi (W ω)) := by ring
            _ = ((∑ m ∈ Finset.Icc 1 r, F m (W ω) (V ω)) +
                    (F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω))) -
                  ((∑ m ∈ Finset.Icc 1 r, F m (W ω) (U ω)) +
                    (F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω))) := by
                rw [hVt, hUt]
            _ = ((∑ m ∈ Finset.Icc 1 r,
                    F m (W ω) (V ω)) - ∑ m ∈ Finset.Icc 1 r,
                    F m (W ω) (U ω)) +
                  (F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω)) -
                  (F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω)) := by ring
            _ = (∑ m ∈ Finset.Icc 1 r,
                  (F m (W ω) (V ω) - F m (W ω) (U ω))) +
                  (F r (W ω + ThetaV ω • V ω) (V ω) - F r (W ω) (V ω)) -
                  (F r (W ω + ThetaU ω • U ω) (U ω) - F r (W ω) (U ω)) := by
                rw [Finset.sum_sub_distrib]
        rw [hfirst,
          hrem_target (W ω + ThetaV ω • V ω) (W ω) (V ω),
          hrem_target (W ω + ThetaU ω • U ω) (W ω) (U ω)] at hphiDiff
        trans phi (W ω + V ω) - phi (W ω + U ω)
        · simpa only [D, hsingle] using hphi_sub (W ω + V ω) (W ω + U ω)
        · simpa only [D, hsingle] using hphiDiff
      · intro hzero
        exact (hr0 hzero).elim
  /- @proof-region region.target-node.session.5450a4dce4456e3d end -/

end Statlib.Imported

