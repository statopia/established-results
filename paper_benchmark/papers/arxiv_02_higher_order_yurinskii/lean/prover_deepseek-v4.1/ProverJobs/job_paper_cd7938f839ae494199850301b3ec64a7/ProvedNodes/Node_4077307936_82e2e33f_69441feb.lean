import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_2981627370_d72facc2_b6a7cba1
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d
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
theorem multiindex_taylor_remainder_bound_82e2e33f : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η σ : ℝ) (hη : 0 < η) (hσ : 0 < σ)
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (W X Y : Ω → Fin d → ℝ) (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hMX : Integrable (fun ω => lpNorm 2 (X ω) ^ ((k : ℝ) + γ)) μ)
    (hMY : Integrable (fun ω => lpNorm 2 (Y ω) ^ ((k : ℝ) + γ)) μ),
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
      fun α x =>
        (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
          ∑ v : Fin (∑ j : Fin d, α j) → Fin d,
            if (∀ j : Fin d,
              (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = j)).card = α j)
            then (iteratedFDeriv ℝ (∑ i : Fin d, α i) (fSmooth A p η σ) x)
              (fun s => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ))
            else 0
    ∃ (Θ_X Θ_Y : Ω → ℝ),
      Measurable Θ_X ∧ Measurable Θ_Y ∧
      (∀ ω, 0 ≤ Θ_X ω ∧ Θ_X ω ≤ 1) ∧
      (∀ ω, 0 ≤ Θ_Y ω ∧ Θ_Y ω ≤ 1) ∧
      (k = 0 → (∀ ω, Θ_X ω = 1 ∧ Θ_Y ω = 1)) ∧
      let RX : Ω → ℝ := fun ω =>
        multiSum k (fun α =>
          multiMono α (X ω) / multiFact α *
            (D α (W ω + Θ_X ω • X ω) - D α (W ω)))
      let RY : Ω → ℝ := fun ω =>
        multiSum k (fun α =>
          multiMono α (Y ω) / multiFact α *
            (D α (W ω + Θ_Y ω • Y ω) - D α (W ω)))
      (∀ᵐ ω ∂μ,
        fSmooth A p η σ (W ω + X ω) - fSmooth A p η σ (W ω) =
          (∑ ell ∈ Finset.Icc 1 k,
            multiSum ell (fun α => multiMono α (X ω) / multiFact α * D α (W ω))) + RX ω) ∧
      (∀ᵐ ω ∂μ,
        fSmooth A p η σ (W ω + Y ω) - fSmooth A p η σ (W ω) =
          (∑ ell ∈ Finset.Icc 1 k,
            multiSum ell (fun α => multiMono α (Y ω) / multiFact α * D α (W ω))) + RY ω) ∧
      Measurable RX ∧ Measurable RY ∧
      Integrable RX μ ∧ Integrable RY μ ∧
      |∫ ω, RX ω ∂μ| ≤
        (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
          (∫ ω, lpNorm 2 (X ω) ^ k * lpNorm p (X ω) ^ γ ∂μ) ∧
      |∫ ω, RY ω ∂μ| ≤
        (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
          (∫ ω, lpNorm 2 (Y ω) ^ k * lpNorm p (Y ω) ^ γ ∂μ) := by
  /- @proof-region region.target-node.session.275eedf30b564603 begin -/
  intro Ω _ μ _ d hd A hA p hp η σ hη hσ k γ hγ0 hγ1 W X Y hW hX hY hMX hMY
  dsimp only
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
    fun α x =>
      (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
        ∑ v : Fin (∑ j : Fin d, α j) → Fin d,
          if (∀ j : Fin d,
            (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = j)).card = α j)
          then (iteratedFDeriv ℝ (∑ i : Fin d, α i) (fSmooth A p η σ) x)
            (fun s => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ))
          else 0
  have hs := PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
    d hd A hA p hp η σ hη hσ
  have h_lpNorm : ∀ (p : ℝ≥0∞) (x : Fin d → ℝ),
      lpNorm p x =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p x := by
    intro p x
    unfold lpNorm
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm
    rfl
  have h_se : ∀ (p : ℝ≥0∞) (η : ℝ),
      strictEnlarge A p η =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η := by
    intro p η
    ext x
    simp only [strictEnlarge,
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge,
      h_lpNorm]
  have h_ds : ∀ (p : ℝ≥0∞) (B : Set (Fin d → ℝ)) (x : Fin d → ℝ),
      distSet p B x =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p B x := by
    intro p B x
    unfold distSet
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
    simp only [h_lpNorm]
  have h_g : gSmooth A p η =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η := by
    funext x
    simp only [gSmooth,
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG,
      h_se, h_ds]
    simp only [max_comm]
  have h_sf : fSmooth A p η σ =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ := by
    unfold fSmooth
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
    simp only [h_g]
  have hf_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) (fSmooth A p η σ) := by
    rw [h_sf]
    exact hs.1
  have hf_cont_k : ContDiff ℝ (k : WithTop ℕ∞) (fSmooth A p η σ) := by
    exact hf_cont.of_le (by simp)
  have hbound : ∀ (m : ℕ), m ≤ k → ∃ M : ℝ, ∀ (x : Fin d → ℝ)
      (t : Fin m → Fin d),
      |(iteratedFDeriv ℝ m (fSmooth A p η σ) x)
        (fun j : Fin m => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))| ≤ M := by
    intro m hm
    refine ⟨(σ ^ m)⁻¹ * Real.sqrt ((Nat.factorial m : ℝ) ^ d), ?_⟩
    let tuple : (L : List (Fin d)) → Fin L.length → (Fin d → ℝ) :=
      fun L => List.rec (motive := fun L => Fin L.length → (Fin d → ℝ))
        (fun i => Fin.elim0 i)
        (fun j _ ih => Fin.snoc ih (Pi.single j (1 : ℝ))) L
    have h_iter_list : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
        ContDiff ℝ (⊤ : WithTop ℕ∞) g →
        (iteratedFDeriv ℝ L.length g x) (tuple L) =
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g) x := by
      intro L
      induction L with
      | nil =>
          intro g x hg
          simp [tuple,
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv,
            iteratedFDeriv_zero_apply]
      | cons j rest ih =>
          intro g x hg
          have hfderiv_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) (fderiv ℝ g) :=
            hg.fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)
          let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
          have hev_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) ev := ev.contDiff
          have hcoord_cont : ContDiff ℝ (⊤ : WithTop ℕ∞)
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) := by
            unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
            simpa [ev] using hev_cont.comp hfderiv_cont
          have h_comp := ContinuousLinearMap.iteratedFDeriv_comp_left
            (𝕜 := ℝ) (g := ev) (f := fun y => fderiv ℝ g y) (x := x)
            (n := (⊤ : WithTop ℕ∞)) hfderiv_cont.contDiffAt
            (i := rest.length) (by simp)
          have h_eval : iteratedFDeriv ℝ rest.length
                (fun y => fderiv ℝ g y (Pi.single j (1 : ℝ))) x (tuple rest)
              = (iteratedFDeriv ℝ rest.length (fun y => fderiv ℝ g y) x
                  (tuple rest)) (Pi.single j (1 : ℝ)) := by
            have h := congrArg (fun F => F (tuple rest)) h_comp
            simpa [Function.comp_def, ev, ContinuousLinearMap.apply_apply] using h
          have htuple : tuple (j :: rest) =
              Fin.snoc (tuple rest) (Pi.single j (1 : ℝ)) := by
            simp [tuple]
          calc
            (iteratedFDeriv ℝ (j :: rest).length g x) (tuple (j :: rest))
                = (iteratedFDeriv ℝ (rest.length + 1) g x)
                    (Fin.snoc (tuple rest) (Pi.single j (1 : ℝ))) := by
                  simpa [htuple]
            _ = (iteratedFDeriv ℝ rest.length (fun y => fderiv ℝ g y) x (tuple rest))
                  (Pi.single j (1 : ℝ)) := by
                  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
            _ = iteratedFDeriv ℝ rest.length
                  (fun y => fderiv ℝ g y (Pi.single j (1 : ℝ))) x (tuple rest) := h_eval.symm
            _ = (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
                    rest (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)) x := by
                  have hIH := ih
                    (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
                    x hcoord_cont
                  simpa [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv] using hIH
            _ = (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
                    (j :: rest) g) x := by
                  rfl
    have tuple_get : ∀ (L : List (Fin d)) (i : Fin L.length),
        tuple L i = Pi.single (L.get (Fin.rev i)) (1 : ℝ) := by
      intro L
      induction L with
      | nil =>
          intro i
          exact Fin.elim0 i
      | cons j rest ih =>
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [tuple, Fin.rev_last]
          · intro k
            simpa [tuple, Fin.snoc_castSucc, Fin.rev_castSucc] using ih k
    have h_iter_forward : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
        ContDiff ℝ (⊤ : WithTop ℕ∞) g →
        (iteratedFDeriv ℝ L.length g x)
          (fun i : Fin L.length => Pi.single (L.get i) (1 : ℝ)) =
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g) x := by
      intro L g x hg
      let v : Fin L.length → (Fin d → ℝ) :=
        fun i => Pi.single (L.get i) (1 : ℝ)
      have hperm := ContDiffAt.iteratedFDeriv_comp_perm
        (𝕜 := ℝ) (f := g) (x := x) hg.contDiffAt
        (n := L.length) (v := v) (σ := Fin.revPerm)
      have hv : (v ∘ ⇑Fin.revPerm) = tuple L := by
        funext i
        rw [Function.comp_apply, tuple_get]
        rfl
      rw [hv] at hperm
      calc
        (iteratedFDeriv ℝ L.length g x) v
            = (iteratedFDeriv ℝ L.length g x) (tuple L) := hperm.symm
        _ = (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g) x :=
            h_iter_list L g x hg
    have hcoord_cont : ∀ (j : Fin d) (g : (Fin d → ℝ) → ℝ),
        ContDiff ℝ (⊤ : WithTop ℕ∞) g →
        ContDiff ℝ (⊤ : WithTop ℕ∞)
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) := by
      intro j g hg
      have hfderiv_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) (fderiv ℝ g) :=
        hg.fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)
      let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
      have hev_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) ev := ev.contDiff
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
      simpa [ev] using hev_cont.comp hfderiv_cont
    have h_iter_perm : ∀ {L₁ L₂ : List (Fin d)} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
        ContDiff ℝ (⊤ : WithTop ℕ∞) g → L₁.Perm L₂ →
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L₁ g) x =
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L₂ g) x := by
      intro L₁ L₂ g x hg hp
      induction hp generalizing g x with
      | nil => rfl
      | cons a hp ih =>
          simp only [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv]
          exact ih (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv a g)
            x (hcoord_cont a g hg)
      | swap a b l =>
          rw [← h_iter_list (b :: a :: l) g x hg,
            ← h_iter_list (a :: b :: l) g x hg]
          let i₁ : Fin (l.length + 2) := (Fin.last l.length).castSucc
          let i₂ : Fin (l.length + 2) := Fin.last (l.length + 1)
          let σ : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap i₁ i₂
          have hperm := ContDiffAt.iteratedFDeriv_comp_perm
            (𝕜 := ℝ) (f := g) (x := x) hg.contDiffAt
            (n := l.length + 2) (v := tuple (a :: b :: l)) (σ := σ)
          have hv : (tuple (a :: b :: l)) ∘ ⇑σ = tuple (b :: a :: l) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [σ, i₁, i₂, tuple, Fin.snoc_last]
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · simp [σ, i₁, i₂, tuple, Fin.snoc_castSucc, Fin.snoc_last]
              · intro k
                simp [σ, i₁, i₂, tuple, Fin.snoc_castSucc, Equiv.swap_apply_of_ne_of_ne]
          rw [hv] at hperm
          simpa [Nat.add_assoc] using hperm
      | trans hp₁ hp₂ ih₁ ih₂ =>
          exact (ih₁ g x hg).trans (ih₂ g x hg)
    have h_mOrder : ∀ (α : Fin d → ℕ),
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
          ∑ j : Fin d, α j := by
      intro α
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder
      rfl
    have h_mFact : ∀ (α : Fin d → ℕ),
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α =
          multiFact α := by
      intro α
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact
        multiFact
      rfl
    have h_sum_count : ∀ (L : List (Fin d)),
        (∑ j : Fin d, List.count j L) = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
          calc
            (∑ j : Fin d, List.count j (a :: L))
                = ∑ j : Fin d, (List.count j L + if (a == j) = true then 1 else 0) := by
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [List.count_cons]
            _ = (∑ j : Fin d, List.count j L) +
                  ∑ j : Fin d, (if (a == j) = true then 1 else 0) := by
                    rw [Finset.sum_add_distrib]
            _ = L.length + 1 := by
                    rw [ih]
                    simp
            _ = (a :: L).length := by simp
    have h_sum_finRange : ∀ (f : Fin d → ℕ),
        (List.map f (List.finRange d)).sum = ∑ i : Fin d, f i := by
      intro f
      rfl
    have hcount_word : ∀ (α : Fin d → ℕ) (j : Fin d),
        List.count j (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α) = α j := by
      intro α j
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
      rw [List.count_flatMap]
      simp only [Function.comp_def, List.count_replicate]
      rw [h_sum_finRange (fun i : Fin d => if (i == j) = true then α i else 0)]
      simp
    intro x t
    let L : List (Fin d) := List.ofFn t
    let α : Fin d → ℕ := fun j => List.count j L
    have hL : L.length = m := List.length_ofFn
    have h_iter_cast : ∀ {n m' : ℕ} (hnm : n = m')
        (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (v : Fin m' → (Fin d → ℝ)),
        (iteratedFDeriv ℝ n f x) (v ∘ Fin.cast hnm) =
          (iteratedFDeriv ℝ m' f x) v := by
      intro n m' hnm
      subst hnm
      intro f x v
      rfl
    have hraw1 : (iteratedFDeriv ℝ m (fSmooth A p η σ) x)
        (fun i : Fin m => Pi.single (t i) (1 : ℝ)) =
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          L (fSmooth A p η σ)) x := by
      have h := h_iter_forward L (fSmooth A p η σ) x hf_cont
      let v : Fin m → (Fin d → ℝ) :=
        fun i => Pi.single (t i) (1 : ℝ)
      have hget : (fun i : Fin L.length => Pi.single (L.get i) (1 : ℝ)) =
          v ∘ Fin.cast hL := by
        funext i
        simp only [Function.comp_apply, v, L, List.get_ofFn]
      have hcast := h_iter_cast hL (fSmooth A p η σ) x v
      rw [← hget] at hcast
      exact hcast.symm.trans h
    have hperm : L.Perm
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α) := by
      rw [List.perm_iff_count]
      intro j
      rw [hcount_word α j]
    have hraw_eq_mpd :
        (iteratedFDeriv ℝ m (fSmooth A p η σ) x)
          (fun i : Fin m => Pi.single (t i) (1 : ℝ)) =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x := by
      rw [hraw1]
      rw [h_iter_perm (L₁ := L)
        (L₂ := PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
        (fSmooth A p η σ) x hf_cont hperm]
      rw [h_sf]
      rfl
    have hα_le : ∀ j : Fin d, α j ≤ m := by
      intro j
      dsimp [α]
      rw [← hL]
      exact List.count_le_length
    have hsumα : (∑ j : Fin d, α j) = m := by
      dsimp [α]
      rw [h_sum_count L, hL]
    have hfact_le : multiFact α ≤ (Nat.factorial m : ℝ) ^ d := by
      unfold multiFact
      calc
        (∏ j : Fin d, (Nat.factorial (α j) : ℝ))
            ≤ ∏ _j : Fin d, (Nat.factorial m : ℝ) := by
                apply Finset.prod_le_prod
                · intro j _
                  exact_mod_cast Nat.zero_le (Nat.factorial (α j))
                · intro j _
                  exact_mod_cast Nat.factorial_le (hα_le j)
        _ = (Nat.factorial m : ℝ) ^ d := by simp
    have hsqrt_le : Real.sqrt (multiFact α) ≤
        Real.sqrt ((Nat.factorial m : ℝ) ^ d) := Real.sqrt_le_sqrt hfact_le
    have hRHS_le :
        (σ ^ PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α)⁻¹ *
            Real.sqrt (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α) ≤
          (σ ^ m)⁻¹ * Real.sqrt ((Nat.factorial m : ℝ) ^ d) := by
      rw [h_mOrder α, hsumα, h_mFact α]
      exact mul_le_mul_of_nonneg_left hsqrt_le
        (le_of_lt (inv_pos.mpr (pow_pos hσ m)))
    calc
      |(iteratedFDeriv ℝ m (fSmooth A p η σ) x)
          (fun i : Fin m => Pi.single (t i) (1 : ℝ))|
          = |PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x| := by
              rw [hraw_eq_mpd]
      _ ≤ (σ ^ PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α)⁻¹ *
            Real.sqrt (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α) :=
            hs.2.2.1 α x
      _ ≤ (σ ^ m)⁻¹ * Real.sqrt ((Nat.factorial m : ℝ) ^ d) := hRHS_le
  haveI : Nonempty (Fin d) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  have h_lpNorm_nonneg : ∀ (q : ℝ≥0∞) (v : Fin d → ℝ), 0 ≤ lpNorm q v := by
    intro q v
    unfold lpNorm
    by_cases hq : q = ⊤
    · simp only [hq, if_true]
      let j0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
      have hmem : |v j0| ∈ Set.range (fun j : Fin d => |v j|) := ⟨j0, rfl⟩
      have hbd : BddAbove (Set.range fun j : Fin d => |v j|) :=
        (Set.finite_range _).bddAbove
      exact le_trans (abs_nonneg _) (le_csSup hbd hmem)
    · simp only [hq, if_false]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (v j)) _)) _
  have h_lp_smul_le : ∀ (q : ℝ≥0∞) (v : Fin d → ℝ) (θ : ℝ),
      1 ≤ q → 0 ≤ θ → θ ≤ 1 → lpNorm q (θ • v) ≤ lpNorm q v := by
    intro q v θ hq1 hθ0 hθ1
    unfold lpNorm
    by_cases hq : q = ⊤
    · simp only [hq, if_true]
      apply csSup_le (Set.range_nonempty (fun j : Fin d => |(θ • v) j|))
      rintro y ⟨j, rfl⟩
      have hle : |(θ • v) j| ≤ |v j| := by
        change |θ * v j| ≤ |v j|
        rw [abs_mul, abs_of_nonneg hθ0]
        calc θ * |v j| ≤ 1 * |v j| := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
          _ = |v j| := one_mul _
      have hbd : BddAbove (Set.range fun j : Fin d => |v j|) :=
        (Set.finite_range _).bddAbove
      exact le_trans hle (le_csSup hbd ⟨j, rfl⟩)
    · simp only [hq, if_false]
      have hrpos : 0 < q.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) hq1)) hq
      have hsumle : (∑ j : Fin d, |(θ • v) j| ^ q.toReal) ≤
          (∑ j : Fin d, |v j| ^ q.toReal) := by
        apply Finset.sum_le_sum
        intro j _
        have hle : |(θ • v) j| ≤ |v j| := by
          change |θ * v j| ≤ |v j|
          rw [abs_mul, abs_of_nonneg hθ0]
          calc θ * |v j| ≤ 1 * |v j| := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
            _ = |v j| := one_mul _
        exact Real.rpow_le_rpow (abs_nonneg _) hle hrpos.le
      have hbase0 : 0 ≤ ∑ j : Fin d, |(θ • v) j| ^ q.toReal :=
        Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      exact Real.rpow_le_rpow hbase0 hsumle (one_div_nonneg.mpr hrpos.le)
  have h_lp2_eq : ∀ x : Fin d → ℝ, lpNorm 2 x = Real.sqrt (∑ j : Fin d, (x j) ^ 2) := by
    intro x
    unfold lpNorm
    simp [Real.sqrt_eq_rpow]
  have h_norm_p_le : ∀ (v : Fin d → ℝ), lpNorm p v ≤ (d : ℝ) * lpNorm 2 v := by
    intro v
    let N : ℝ := lpNorm 2 v
    have hN0 : 0 ≤ N := h_lpNorm_nonneg 2 v
    have hcoord_le_N : ∀ j : Fin d, |v j| ≤ N := by
      intro j
      have hsq_le : (v j) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2 := by
        exact Finset.single_le_sum (f := fun i : Fin d => (v i) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      dsimp [N]
      rw [h_lp2_eq]
      simpa [Real.sqrt_sq_eq_abs] using hsqrt
    unfold lpNorm
    by_cases hp_top : p = ⊤
    · simp only [hp_top, if_true]
      apply csSup_le (Set.range_nonempty (fun j : Fin d => |v j|))
      rintro y ⟨j, rfl⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      calc
        |v j| ≤ N := hcoord_le_N j
        _ ≤ (d : ℝ) * N := by nlinarith
    · simp only [hp_top, if_false]
      have hp0 : p ≠ 0 := by
        exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) hp)
      have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hr1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp
      have hsum_le : (∑ j : Fin d, |v j| ^ p.toReal) ≤
          (d : ℝ) * N ^ p.toReal := by
        calc
          (∑ j : Fin d, |v j| ^ p.toReal)
              ≤ ∑ j : Fin d, N ^ p.toReal := by
                  apply Finset.sum_le_sum
                  intro j _
                  exact Real.rpow_le_rpow (abs_nonneg _) (hcoord_le_N j) hrpos.le
          _ = (d : ℝ) * N ^ p.toReal := by
                  simp
      have hsum0 : 0 ≤ ∑ j : Fin d, |v j| ^ p.toReal :=
        Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      have hbase_le := Real.rpow_le_rpow hsum0 hsum_le (one_div_nonneg.mpr hrpos.le)
      have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hdN0 : 0 ≤ (d : ℝ) * N := mul_nonneg hd0 hN0
      have hprod0 : 0 ≤ (d : ℝ) * N ^ p.toReal :=
        mul_nonneg hd0 (Real.rpow_nonneg hN0 _)
      have hsqrt_prod0 : 0 ≤ ((d : ℝ) * N ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_nonneg hprod0 _
      have hpowcmp : (((d : ℝ) * N ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal ≤
          ((d : ℝ) * N) ^ p.toReal := by
        have hlhs : (((d : ℝ) * N ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal =
            (d : ℝ) * N ^ p.toReal := by
          rw [one_div]
          exact Real.rpow_inv_rpow hprod0 (ne_of_gt hrpos)
        rw [hlhs, Real.mul_rpow hd0 hN0]
        have hd_le_dr : (d : ℝ) ≤ (d : ℝ) ^ p.toReal := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hd1 hr1
        have := mul_le_mul_of_nonneg_right hd_le_dr (Real.rpow_nonneg hN0 p.toReal)
        simpa [mul_comm] using this
      have hfinalpow : ((d : ℝ) * N ^ p.toReal) ^ (1 / p.toReal) ≤ (d : ℝ) * N :=
        (Real.rpow_le_rpow_iff hsqrt_prod0 hdN0 hrpos).mp hpowcmp
      exact le_trans hbase_le hfinalpow
  have h_multi_sq : ∀ (v : Fin d → ℝ),
      multiSum k (fun α => multiFact α * (multiMono α v / multiFact α) ^ 2) =
        (lpNorm 2 v) ^ (2 * k) / (Nat.factorial k : ℝ) := by
    intro v
    have hfact_ne : ∀ α : Fin d → ℕ, multiFact α ≠ 0 := by
      intro α
      unfold multiFact
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => by
        exact_mod_cast Nat.factorial_ne_zero (α j))
    have hmulti :
        multiSum k (fun α => multiFact α * (multiMono α v / multiFact α) ^ 2)
          = ∑ β ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
              multiFact β * (multiMono β v / multiFact β) ^ 2 := by
      unfold multiSum
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun α _ => fun j : Fin d => (α j : ℕ)) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_piAntidiag]
        have hsum : (∑ j : Fin d, (α j : ℕ)) = k := (Finset.mem_filter.mp hα).2
        exact ⟨hsum, by simp⟩
      · intro α₁ _ α₂ _ h
        funext j
        exact Fin.ext (congrFun h j)
      · intro β hβ
        have hsum : (∑ j : Fin d, β j) = k := (Finset.mem_piAntidiag.mp hβ).1
        have hle : ∀ j : Fin d, β j ≤ k := by
          intro j
          rw [← hsum]
          exact Finset.single_le_sum (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ j)
        refine ⟨fun j => ⟨β j, Nat.lt_succ_of_le (hle j)⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa using hsum
        · funext j
          rfl
      · intro α hα
        rfl
    have hprod : ∀ β : Fin d → ℕ,
        (∏ j : Fin d, ((v j) ^ 2) ^ (β j)) = (multiMono β v) ^ 2 := by
      intro β
      unfold multiMono
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hsum_mul : (Nat.factorial k : ℝ) *
        (∑ β ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
          multiFact β * (multiMono β v / multiFact β) ^ 2)
        = (∑ j : Fin d, (v j) ^ 2) ^ k := by
      rw [Finset.mul_sum]
      trans ∑ β ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
          (Nat.multinomial (Finset.univ : Finset (Fin d)) β : ℝ) *
            (∏ j : Fin d, ((v j) ^ 2) ^ (β j))
      · apply Finset.sum_congr rfl
        intro β hβ
        have hsumβ : (∑ j : Fin d, β j) = k := (Finset.mem_piAntidiag.mp hβ).1
        rw [hprod β]
        have hM : multiFact β ≠ 0 := hfact_ne β
        have hspec : (Nat.factorial k : ℝ) =
            multiFact β * (Nat.multinomial (Finset.univ : Finset (Fin d)) β : ℝ) := by
          have h := congrArg (fun n : ℕ => (n : ℝ))
            (Nat.multinomial_spec (Finset.univ : Finset (Fin d)) β)
          simpa [multiFact, hsumβ] using h.symm
        rw [hspec]
        field_simp [hM]
      · exact (Finset.sum_pow_eq_sum_piAntidiag
          (s := (Finset.univ : Finset (Fin d)))
          (f := fun j : Fin d => (v j) ^ 2) (n := k)).symm
    rw [hmulti]
    have hlp_pow : (lpNorm 2 v) ^ (2 * k) = (∑ j : Fin d, (v j) ^ 2) ^ k := by
      rw [h_lp2_eq]
      rw [pow_mul, Real.sq_sqrt]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
    rw [hlp_pow]
    have hkpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    rw [← hsum_mul]
    field_simp [hkpos]
  have h_lp2_cont : Continuous (fun x : Fin d → ℝ => lpNorm 2 x) := by
    simp_rw [h_lp2_eq]
    exact Real.continuous_sqrt.comp
      (continuous_finset_sum Finset.univ (fun j _ => (continuous_apply j).pow 2))
  have hmom_of : ∀ (Z : Ω → Fin d → ℝ),
      Measurable Z →
      Integrable (fun ω => lpNorm 2 (Z ω) ^ ((k : ℝ) + γ)) μ →
      1 ≤ k → Integrable (fun ω => lpNorm 2 (Z ω) ^ k) μ := by
    intro Z hZ hMZ hk
    have hZ0 : ∀ ω, 0 ≤ lpNorm 2 (Z ω) := fun ω => by
      rw [h_lp2_eq]
      exact Real.sqrt_nonneg _
    have hle : ∀ ω, lpNorm 2 (Z ω) ^ k ≤ 1 + lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) := by
      intro ω
      by_cases hsmall : lpNorm 2 (Z ω) ≤ 1
      · have hpow : lpNorm 2 (Z ω) ^ k ≤ 1 := pow_le_one₀ (hZ0 ω) hsmall
        have hr : 0 ≤ lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) := Real.rpow_nonneg (hZ0 ω) _
        linarith
      · push_neg at hsmall
        have hexp : (k : ℝ) ≤ (k : ℝ) + γ := by linarith
        have hpowr : lpNorm 2 (Z ω) ^ (k : ℝ) ≤ lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) :=
          (Real.monotone_rpow_of_base_ge_one hsmall.le) hexp
        have hnat : lpNorm 2 (Z ω) ^ k = lpNorm 2 (Z ω) ^ (k : ℝ) := by
          rw [Real.rpow_natCast]
        linarith
    have hmajor : Integrable (fun ω => (1 : ℝ) + lpNorm 2 (Z ω) ^ ((k : ℝ) + γ)) μ := by
      simpa [add_comm] using (hMZ.add (MeasureTheory.integrable_const (1 : ℝ)))
    have hmeas : AEStronglyMeasurable (fun ω => lpNorm 2 (Z ω) ^ k) μ :=
      ((h_lp2_cont.pow k).measurable.comp hZ).aestronglyMeasurable
    refine MeasureTheory.Integrable.mono hmajor hmeas ?_
    filter_upwards with ω
    have hf_nonneg : 0 ≤ lpNorm 2 (Z ω) ^ k := pow_nonneg (hZ0 ω) k
    have hg_nonneg : 0 ≤ (1 : ℝ) + lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) :=
      add_nonneg zero_le_one (Real.rpow_nonneg (hZ0 ω) _)
    have hleω := hle ω
    simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hZ0 ω), abs_of_nonneg hg_nonneg] using hleω
  have hmomX : 1 ≤ k → Integrable (fun ω => lpNorm 2 (X ω) ^ k) μ :=
    hmom_of X hX hMX
  have hmomY : 1 ≤ k → Integrable (fun ω => lpNorm 2 (Y ω) ^ k) μ :=
    hmom_of Y hY hMY
  have hTX := ext_aliprantis_and_border_2006_theorem_18_18_4e38c0b2
    μ d k W X hW hX (fSmooth A p η σ) hf_cont_k hbound hmomX
  have hTY := ext_aliprantis_and_border_2006_theorem_18_18_4e38c0b2
    μ d k W Y hW hY (fSmooth A p η σ) hf_cont_k hbound hmomY
  have h_regroup : ∀ (m : ℕ) (v z : Fin d → ℝ),
      (∑ t : Fin m → Fin d,
        (iteratedFDeriv ℝ m (fSmooth A p η σ) z)
            (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
          (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ)) =
        multiSum m (fun α => multiMono α v / multiFact α * D α z) := by
    intro m v z
    let F : (Fin m → Fin d) → ℝ := fun t =>
      (iteratedFDeriv ℝ m (fSmooth A p η σ) z)
        (fun s : Fin m => Pi.single (t s) (1 : ℝ))
    let c : (Fin m → Fin d) → (Fin d → Fin (m + 1)) := fun t j =>
      ⟨(Finset.univ.filter (fun s : Fin m => t s = j)).card,
        Nat.lt_succ_of_le (by
          have hle := Finset.card_filter_le (Finset.univ : Finset (Fin m))
            (fun s : Fin m => t s = j)
          simpa using hle)⟩
    have hsum_c : ∀ t : Fin m → Fin d,
        (∑ j : Fin d, (c t j : ℕ)) = m := by
      intro t
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := t) (s := Finset.univ) (t := Finset.univ)
        (by intro a _; simp)
      simpa [c] using hcard.symm
    have hprod_c : ∀ t : Fin m → Fin d,
        (∏ s : Fin m, v (t s)) = multiMono (fun j => (c t j : ℕ)) v := by
      intro t
      unfold multiMono
      rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin m)) t
        (fun s => v (t s))]
      apply Finset.prod_congr rfl
      intro j _
      calc
        (∏ s ∈ Finset.univ.filter (fun s : Fin m => t s = j), v (t s))
            = ∏ _s ∈ Finset.univ.filter (fun s : Fin m => t s = j), v j := by
                apply Finset.prod_congr rfl
                intro s hs
                rw [(Finset.mem_filter.mp hs).2]
        _ = (v j) ^ (c t j : ℕ) := by
                rw [Finset.prod_const]
    have hgroup :
        (∑ t : Fin m → Fin d,
          (iteratedFDeriv ℝ m (fSmooth A p η σ) z)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
            (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ))
          = ∑ β : Fin d → Fin (m + 1),
              ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β),
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) * F t := by
      calc
        (∑ t : Fin m → Fin d,
          (iteratedFDeriv ℝ m (fSmooth A p η σ) z)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
            (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ))
            = ∑ t : Fin m → Fin d,
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) * F t := by
                apply Finset.sum_congr rfl
                intro t _
                simp only [F]
                ring
        _ = ∑ β : Fin d → Fin (m + 1),
              ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β),
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) * F t := by
                rw [Finset.sum_fiberwise]
    have hsum_fiber :
        (∑ β : Fin d → Fin (m + 1),
            ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β),
              (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) * F t)
          = multiSum m (fun α => multiMono α v / multiFact α * D α z) := by
      unfold multiSum
      apply Finset.sum_congr rfl
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = m
      · rw [if_pos hβ]
        let βn : Fin d → ℕ := fun j => (β j : ℕ)
        have hfib :
            (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β),
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) * F t)
              = (multiMono βn v / (Nat.factorial m : ℝ)) *
                (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β), F t) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          have hct : c t = β := (Finset.mem_filter.mp ht).2
          have hp := hprod_c t
          rw [hct] at hp
          rw [hp]
        have hD :
            D (fun j : Fin d => (β j : ℕ)) z =
              (multiFact (fun j : Fin d => (β j : ℕ)) / (Nat.factorial m : ℝ)) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β), F t := by
          change D βn z = (multiFact βn / (Nat.factorial m : ℝ)) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin d => c t = β), F t
          simp only [D]
          rw [hβ]
          congr 1
          simp only [F]
          rw [← Finset.sum_filter]
          have hfilter :
              Finset.univ.filter (fun u : Fin m → Fin d =>
                ∀ j : Fin d,
                  (Finset.univ.filter (fun s : Fin m => u s = j)).card = βn j)
                = Finset.univ.filter (fun u : Fin m → Fin d => c u = β) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hcond
              funext j
              exact Fin.ext (hcond j)
            · intro hceq j
              exact congrArg Fin.val (congrFun hceq j)
          rw [hfilter]
        have hM : multiFact (fun j : Fin d => (β j : ℕ)) ≠ 0 := by
          unfold multiFact
          exact Finset.prod_ne_zero_iff.mpr (fun j _ => by
            exact_mod_cast Nat.factorial_ne_zero ((β j : ℕ)))
        rw [hfib]
        dsimp only
        rw [hD]
        field_simp [hM]
        ring
      · rw [if_neg hβ]
        apply Finset.sum_eq_zero
        intro t ht
        exfalso
        have hct : c t = β := (Finset.mem_filter.mp ht).2
        apply hβ
        rw [← hct]
        exact hsum_c t
    exact hgroup.trans hsum_fiber
  have h_regroup_diff : ∀ (m : ℕ) (v z₁ z₂ : Fin d → ℝ),
      (∑ t : Fin m → Fin d,
        (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) *
          ((iteratedFDeriv ℝ m (fSmooth A p η σ) z₂)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ)) -
            (iteratedFDeriv ℝ m (fSmooth A p η σ) z₁)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ)))) =
        multiSum m (fun α => multiMono α v / multiFact α * (D α z₂ - D α z₁)) := by
    intro m v z₁ z₂
    have h₂ := h_regroup m v z₂
    have h₁ := h_regroup m v z₁
    calc
      (∑ t : Fin m → Fin d,
        (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ) *
          ((iteratedFDeriv ℝ m (fSmooth A p η σ) z₂)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ)) -
            (iteratedFDeriv ℝ m (fSmooth A p η σ) z₁)
              (fun s : Fin m => Pi.single (t s) (1 : ℝ))))
          = (∑ t : Fin m → Fin d,
              (iteratedFDeriv ℝ m (fSmooth A p η σ) z₂)
                  (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ)) -
            (∑ t : Fin m → Fin d,
              (iteratedFDeriv ℝ m (fSmooth A p η σ) z₁)
                  (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                (∏ s : Fin m, v (t s)) / (Nat.factorial m : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro t _
              ring
      _ = multiSum m (fun α => multiMono α v / multiFact α * D α z₂) -
            multiSum m (fun α => multiMono α v / multiFact α * D α z₁) := by
              rw [h₂, h₁]
      _ = multiSum m (fun α => multiMono α v / multiFact α * (D α z₂ - D α z₁)) := by
              unfold multiSum
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro α _
              by_cases h : (∑ j : Fin d, (α j : ℕ)) = m
              · simp only [h, if_true]
                ring
              · simp [h]
  have h_exists_theta :
      ∃ (Θ_X Θ_Y : Ω → ℝ),
        Measurable Θ_X ∧ Measurable Θ_Y ∧
        (∀ ω, 0 ≤ Θ_X ω ∧ Θ_X ω ≤ 1) ∧
        (∀ ω, 0 ≤ Θ_Y ω ∧ Θ_Y ω ≤ 1) ∧
        (k = 0 → (∀ ω, Θ_X ω = 1 ∧ Θ_Y ω = 1)) ∧
        (∀ᵐ ω ∂μ,
          fSmooth A p η σ (W ω + X ω) - fSmooth A p η σ (W ω) =
            (∑ m ∈ Finset.Icc 1 k,
              ∑ t : Fin m → Fin d,
                (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                    (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                  (∏ s : Fin m, X ω (t s)) / (Nat.factorial m : ℝ)) +
            (∑ t : Fin k → Fin d,
              (∏ s : Fin k, X ω (t s)) / (Nat.factorial k : ℝ) *
                ((iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω + Θ_X ω • X ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)) -
                  (iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ))))) ∧
        (∀ᵐ ω ∂μ,
          fSmooth A p η σ (W ω + Y ω) - fSmooth A p η σ (W ω) =
            (∑ m ∈ Finset.Icc 1 k,
              ∑ t : Fin m → Fin d,
                (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                    (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                  (∏ s : Fin m, Y ω (t s)) / (Nat.factorial m : ℝ)) +
            (∑ t : Fin k → Fin d,
              (∏ s : Fin k, Y ω (t s)) / (Nat.factorial k : ℝ) *
                ((iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω + Θ_Y ω • Y ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)) -
                  (iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ))))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨fun _ => 1, fun _ => 1, measurable_const, measurable_const,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro ω; simp
      · intro ω; simp
      · intro _ ω; simp
      · filter_upwards with ω
        simp [one_smul, iteratedFDeriv_zero_apply]
      · filter_upwards with ω
        simp [one_smul, iteratedFDeriv_zero_apply]
    · have hk1 : 1 ≤ k := hkpos
      rcases hTX.1 hk1 with ⟨θX, hθXm, hθXae, hθXid⟩
      rcases hTY.1 hk1 with ⟨θY, hθYm, hθYae, hθYid⟩
      let Θ_X : Ω → ℝ := fun ω => max 0 (min 1 (θX ω))
      let Θ_Y : Ω → ℝ := fun ω => max 0 (min 1 (θY ω))
      refine ⟨Θ_X, Θ_Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact measurable_const.max (measurable_const.min hθXm)
      · exact measurable_const.max (measurable_const.min hθYm)
      · intro ω
        exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      · intro ω
        exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      · intro hk0
        omega
      · filter_upwards [hθXid, hθXae] with ω hord hb
        have hclip : Θ_X ω = θX ω := by
          dsimp [Θ_X]
          rw [min_eq_right hb.2, max_eq_right hb.1]
        rw [hclip] at *
        linarith
      · filter_upwards [hθYid, hθYae] with ω hord hb
        have hclip : Θ_Y ω = θY ω := by
          dsimp [Θ_Y]
          rw [min_eq_right hb.2, max_eq_right hb.1]
        rw [hclip] at *
        linarith
  obtain ⟨Θ_X, Θ_Y, hΘXm, hΘYm, hΘXb, hΘYb, hΘ0, hTaylorX, hTaylorY⟩ := h_exists_theta
  let RX : Ω → ℝ := fun ω =>
    multiSum k (fun α =>
      multiMono α (X ω) / multiFact α *
        (D α (W ω + Θ_X ω • X ω) - D α (W ω)))
  let RY : Ω → ℝ := fun ω =>
    multiSum k (fun α =>
      multiMono α (Y ω) / multiFact α *
        (D α (W ω + Θ_Y ω • Y ω) - D α (W ω)))
  have hIdX : ∀ᵐ ω ∂μ,
      fSmooth A p η σ (W ω + X ω) - fSmooth A p η σ (W ω) =
        (∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun α => multiMono α (X ω) / multiFact α * D α (W ω))) + RX ω := by
    filter_upwards [hTaylorX] with ω hord
    have hP : (∑ m ∈ Finset.Icc 1 k,
          ∑ t : Fin m → Fin d,
            (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
              (∏ s : Fin m, X ω (t s)) / (Nat.factorial m : ℝ)) =
        ∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun α => multiMono α (X ω) / multiFact α * D α (W ω)) := by
      apply Finset.sum_congr rfl
      intro m _
      exact h_regroup m (X ω) (W ω)
    have hQ := h_regroup_diff k (X ω) (W ω) (W ω + Θ_X ω • X ω)
    calc
      fSmooth A p η σ (W ω + X ω) - fSmooth A p η σ (W ω)
          = (∑ t : Fin k → Fin d,
              (∏ s : Fin k, X ω (t s)) / (Nat.factorial k : ℝ) *
                ((iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω + Θ_X ω • X ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)) -
                  (iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)))) +
            (∑ m ∈ Finset.Icc 1 k,
              ∑ t : Fin m → Fin d,
                (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                    (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                  (∏ s : Fin m, X ω (t s)) / (Nat.factorial m : ℝ)) := by
              linarith
      _ = RX ω + (∑ ell ∈ Finset.Icc 1 k,
            multiSum ell (fun α => multiMono α (X ω) / multiFact α * D α (W ω))) := by
              rw [hQ, hP]
      _ = _ := by ring
  have hIdY : ∀ᵐ ω ∂μ,
      fSmooth A p η σ (W ω + Y ω) - fSmooth A p η σ (W ω) =
        (∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun α => multiMono α (Y ω) / multiFact α * D α (W ω))) + RY ω := by
    filter_upwards [hTaylorY] with ω hord
    have hP : (∑ m ∈ Finset.Icc 1 k,
          ∑ t : Fin m → Fin d,
            (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
              (∏ s : Fin m, Y ω (t s)) / (Nat.factorial m : ℝ)) =
        ∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun α => multiMono α (Y ω) / multiFact α * D α (W ω)) := by
      apply Finset.sum_congr rfl
      intro m _
      exact h_regroup m (Y ω) (W ω)
    have hQ := h_regroup_diff k (Y ω) (W ω) (W ω + Θ_Y ω • Y ω)
    calc
      fSmooth A p η σ (W ω + Y ω) - fSmooth A p η σ (W ω)
          = (∑ t : Fin k → Fin d,
              (∏ s : Fin k, Y ω (t s)) / (Nat.factorial k : ℝ) *
                ((iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω + Θ_Y ω • Y ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)) -
                  (iteratedFDeriv ℝ k (fSmooth A p η σ) (W ω))
                    (fun s : Fin k => Pi.single (t s) (1 : ℝ)))) +
            (∑ m ∈ Finset.Icc 1 k,
              ∑ t : Fin m → Fin d,
                (iteratedFDeriv ℝ m (fSmooth A p η σ) (W ω))
                    (fun s : Fin m => Pi.single (t s) (1 : ℝ)) *
                  (∏ s : Fin m, Y ω (t s)) / (Nat.factorial m : ℝ)) := by
              linarith
      _ = RY ω + (∑ ell ∈ Finset.Icc 1 k,
            multiSum ell (fun α => multiMono α (Y ω) / multiFact α * D α (W ω))) := by
              rw [hQ, hP]
      _ = _ := by ring
  have h_point_of : ∀ (Z : Ω → Fin d → ℝ) (Θ : Ω → ℝ),
      (∀ ω, 0 ≤ Θ ω ∧ Θ ω ≤ 1) →
      ∀ ω,
        |multiSum k (fun α =>
          multiMono α (Z ω) / multiFact α *
            (D α (W ω + Θ ω • Z ω) - D α (W ω)))| ≤
        (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
          (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) := by
    intro Z Θ hΘ ω
    let v : Fin d → ℝ := Z ω
    let c : (Fin d → ℕ) → ℝ := fun α => multiMono α v / multiFact α
    have hchild := smooth_derivative_increment_combination_bound_d72facc2
      d hd A hA p hp η hη σ hσ k γ hγ0 hγ1 (W ω) (Θ ω • v) c
    have hbasis : ∀ {n : ℕ} (w : Fin n → Fin d),
        (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) =
          (fun s j => if j = w s then (1 : ℝ) else 0) := by
      intro n w
      funext s j
      by_cases h : j = w s
      · subst h
        simp
      · simp [Pi.single, Function.update, h]
    have hchild' : |multiSum k (fun α =>
          c α * (D α (W ω + Θ ω • v) - D α (W ω)))| ≤
        (lpNorm p (Θ ω • v) ^ γ / (σ ^ k * η ^ γ)) *
          Real.sqrt (multiSum k (fun α => multiFact α * (c α) ^ 2)) := by
      simpa only [D, c, Finset.card_filter, hbasis] using hchild
    have hsmul : lpNorm p (Θ ω • v) ≤ lpNorm p v :=
      h_lp_smul_le p v (Θ ω) hp (hΘ ω).1 (hΘ ω).2
    have hpow_le : lpNorm p (Θ ω • v) ^ γ ≤ lpNorm p v ^ γ :=
      Real.rpow_le_rpow (h_lpNorm_nonneg p _) hsmul hγ0.le
    let S : ℝ := multiSum k (fun α => multiFact α * (c α) ^ 2)
    have hS_eq : S = (lpNorm 2 v) ^ (2 * k) / (Nat.factorial k : ℝ) :=
      h_multi_sq v
    have hN0 : 0 ≤ lpNorm 2 v := h_lpNorm_nonneg 2 v
    have hfact_pos : 0 < (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hsqrt_fact_pos : 0 < Real.sqrt (Nat.factorial k : ℝ) :=
      Real.sqrt_pos.mpr hfact_pos
    have hsqrtS : Real.sqrt S = (lpNorm 2 v) ^ k / Real.sqrt (Nat.factorial k : ℝ) := by
      rw [hS_eq, Real.sqrt_div (pow_nonneg hN0 (2 * k))]
      have hpow : (lpNorm 2 v) ^ (2 * k) = ((lpNorm 2 v) ^ k) ^ 2 := by
        rw [two_mul, pow_add, pow_two]
      rw [hpow, Real.sqrt_sq_eq_abs, abs_of_nonneg (pow_nonneg hN0 k)]
    have hNk0 : 0 ≤ (lpNorm 2 v) ^ k := pow_nonneg hN0 k
    have hden_pos : 0 < σ ^ k * η ^ γ :=
      mul_pos (pow_pos hσ k) (Real.rpow_pos_of_pos hη γ)
    have hA_nonneg : 0 ≤ lpNorm p (Θ ω • v) ^ γ :=
      Real.rpow_nonneg (h_lpNorm_nonneg p _) γ
    have hB_nonneg : 0 ≤ lpNorm p v ^ γ :=
      Real.rpow_nonneg (h_lpNorm_nonneg p v) γ
    have hAN_le : lpNorm p (Θ ω • v) ^ γ * (lpNorm 2 v) ^ k ≤
        lpNorm p v ^ γ * (lpNorm 2 v) ^ k :=
      mul_le_mul_of_nonneg_right hpow_le hNk0
    have hcoef_nonneg : 0 ≤ 1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ) := by
      positivity
    have hfinal := mul_le_mul_of_nonneg_left hAN_le hcoef_nonneg
    calc
      |multiSum k (fun α =>
          multiMono α (Z ω) / multiFact α *
            (D α (W ω + Θ ω • Z ω) - D α (W ω)))| 
          = |multiSum k (fun α =>
              c α * (D α (W ω + Θ ω • v) - D α (W ω)))| := by rfl
      _ ≤ (lpNorm p (Θ ω • v) ^ γ / (σ ^ k * η ^ γ)) * Real.sqrt S := hchild'
      _ = (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
            ((lpNorm 2 v) ^ k * lpNorm p (Θ ω • v) ^ γ) := by
              rw [hsqrtS]
              field_simp [ne_of_gt hden_pos, ne_of_gt hsqrt_fact_pos]
      _ ≤ (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
            ((lpNorm 2 v) ^ k * lpNorm p v ^ γ) := by
              have hprod_le : (lpNorm 2 v) ^ k * lpNorm p (Θ ω • v) ^ γ ≤
                  (lpNorm 2 v) ^ k * lpNorm p v ^ γ :=
                mul_le_mul_of_nonneg_left hpow_le hNk0
              exact mul_le_mul_of_nonneg_left hprod_le hcoef_nonneg
  have h_lp_cont : ∀ (q : ℝ≥0∞), 1 ≤ q →
      Continuous (fun x : Fin d → ℝ => lpNorm q x) := by
    intro q hq
    by_cases htop : q = ⊤
    · subst q
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr this
      have hEq : (fun x : Fin d → ℝ => lpNorm ⊤ x) =
          fun x => (Finset.univ : Finset (Fin d)).sup' hne (fun j => |x j|) := by
        funext x
        apply le_antisymm
        · apply csSup_le
          · exact ⟨|x (Classical.arbitrary (Fin d))|, ⟨Classical.arbitrary _, rfl⟩⟩
          · rintro y ⟨j, rfl⟩
            exact Finset.le_sup' (fun j => |x j|) (Finset.mem_univ j)
        · apply Finset.sup'_le
          intro j _
          simp only [lpNorm, if_pos rfl]
          exact le_csSup (Set.toFinite _).bddAbove ⟨j, rfl⟩
      rw [hEq]
      have hcont_sup : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
          Continuous (fun x : Fin d → ℝ => s.sup' hs (fun j => |x j|)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | @insert a s ha ih =>
            intro hs
            by_cases hs0 : s = ∅
            · subst s
              have hfun : (fun x : Fin d → ℝ =>
                    ((insert a ∅ : Finset (Fin d))).sup' hs (fun j => |x j|)) =
                  fun x => |x a| := by
                funext x
                simp
              rw [hfun]
              exact (continuous_apply a).abs
            · have hsn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
              have hEq' : (fun x : Fin d → ℝ =>
                    ((insert a s : Finset (Fin d))).sup' hs (fun j => |x j|)) =
                  fun x => max |x a| (s.sup' hsn (fun j => |x j|)) := by
                funext x
                apply le_antisymm
                · apply Finset.sup'_le
                  intro j hj
                  rcases Finset.mem_insert.mp hj with rfl | hj
                  · exact le_max_left _ _
                  · exact le_trans (Finset.le_sup' (fun j => |x j|) hj) (le_max_right _ _)
                · apply max_le
                  · exact Finset.le_sup' (fun j => |x j|) (Finset.mem_insert_self a s)
                  · apply Finset.sup'_le
                    intro j hj
                    exact Finset.le_sup' (fun j => |x j|) (Finset.mem_insert_of_mem hj)
              rw [hEq']
              exact (continuous_apply a).abs.max (ih hsn)
      exact hcont_sup Finset.univ hne
    · have hqpos : 0 < q.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq)) htop
      have hpow : 0 ≤ q.toReal := hqpos.le
      have hinv : 0 ≤ 1 / q.toReal := one_div_nonneg.mpr hqpos.le
      have hEq : (fun x : Fin d → ℝ => lpNorm q x) =
          fun x => (∑ j : Fin d, |x j| ^ q.toReal) ^ (1 / q.toReal) := by
        funext x
        simp [lpNorm, htop]
      rw [hEq]
      apply Continuous.rpow_const
      · apply continuous_finset_sum
        intro j _
        exact (continuous_apply j).abs.rpow_const (fun _ => Or.inr hpow)
      · intro _
        exact Or.inr hinv
  have hcont_iter : ∀ n : ℕ, Continuous (fun x : Fin d → ℝ =>
      iteratedFDeriv ℝ n (fSmooth A p η σ) x) := by
    intro n
    exact ContDiff.continuous_iteratedFDeriv (m := n) (n := ⊤) (by simp) hf_cont
  have hcont_mono : ∀ α : Fin d → ℕ,
      Continuous (fun x : Fin d → ℝ => multiMono α x) := by
    intro α
    unfold multiMono
    apply continuous_finset_prod
    intro j _
    exact (continuous_apply j).pow (α j)
  have hcont_D : ∀ α : Fin d → ℕ, Continuous (fun x : Fin d → ℝ => D α x) := by
    intro α
    simp only [D]
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro v _
    let ev := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (∑ j : Fin d, α j) => Fin d → ℝ) ℝ
      (fun s : Fin (∑ j : Fin d, α j) =>
        (Pi.single (v s) (1 : ℝ) : Fin d → ℝ))
    have hbase : Continuous (fun x : Fin d → ℝ =>
        (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x)
          (fun s => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ))) :=
      ev.continuous.comp (hcont_iter (∑ j : Fin d, α j))
    by_cases hv : ∀ j : Fin d,
      (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = j)).card = α j
    · simpa only [if_pos hv] using hbase
    · simp only [if_neg hv]
      exact continuous_const
  let C : ℝ := 1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have h_rem : ∀ (Z : Ω → Fin d → ℝ) (Θ : Ω → ℝ),
      Measurable Z → Measurable Θ →
      (∀ ω, 0 ≤ Θ ω ∧ Θ ω ≤ 1) →
      Integrable (fun ω => lpNorm 2 (Z ω) ^ ((k : ℝ) + γ)) μ →
      let R : Ω → ℝ := fun ω =>
        multiSum k (fun α =>
          multiMono α (Z ω) / multiFact α *
            (D α (W ω + Θ ω • Z ω) - D α (W ω)))
      Measurable R ∧ Integrable R μ ∧
        |∫ ω, R ω ∂μ| ≤ C *
          (∫ ω, lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ ∂μ) := by
    intro Z Θ hZ hΘm hΘb hMZ
    let R : Ω → ℝ := fun ω =>
      multiSum k (fun α =>
        multiMono α (Z ω) / multiFact α *
          (D α (W ω + Θ ω • Z ω) - D α (W ω)))
    have hRmeas : Measurable R := by
      dsimp only [R]
      unfold multiSum
      refine Finset.measurable_sum (s := Finset.univ) ?_
      intro α _
      by_cases hα : (∑ j : Fin d, (α j : ℕ)) = k
      · simp only [if_pos hα]
        let αn : Fin d → ℕ := fun j => (α j : ℕ)
        have hMono : Measurable (fun ω => multiMono αn (Z ω) / multiFact αn) :=
          ((hcont_mono αn).measurable.comp hZ).div measurable_const
        have hD2 : Measurable (fun ω => D αn (W ω + Θ ω • Z ω)) :=
          (hcont_D αn).measurable.comp (hW.add (hΘm.smul hZ))
        have hD1 : Measurable (fun ω => D αn (W ω)) :=
          (hcont_D αn).measurable.comp hW
        exact hMono.mul (hD2.sub hD1)
      · simp only [if_neg hα]
        exact measurable_const
    have hRbound : ∀ ω, |R ω| ≤
        C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) := by
      intro ω
      exact h_point_of Z Θ hΘb ω
    have hpowadd : ∀ (a : ℝ), 0 ≤ a →
        a ^ k * a ^ γ = a ^ ((k : ℝ) + γ) := by
      intro a ha
      by_cases h0 : a = 0
      · subst a
        simp [Real.zero_rpow hγ0.ne',
          Real.zero_rpow (by linarith [hγ0] : (k : ℝ) + γ ≠ 0)]
      · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
        rw [← Real.rpow_natCast]
        rw [Real.rpow_add hpos]
    have hprod_bound : ∀ ω,
        lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ ≤
          (d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) := by
      intro ω
      have ha0 := h_lpNorm_nonneg 2 (Z ω)
      have hb := h_norm_p_le (Z ω)
      have hbp : lpNorm p (Z ω) ^ γ ≤
          ((d : ℝ) * lpNorm 2 (Z ω)) ^ γ :=
        Real.rpow_le_rpow (h_lpNorm_nonneg p _) hb hγ0.le
      have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
      have hmul : ((d : ℝ) * lpNorm 2 (Z ω)) ^ γ =
          (d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ γ := Real.mul_rpow hd0 ha0
      have hbp' : lpNorm p (Z ω) ^ γ ≤
          (d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ γ := by
        rwa [hmul] at hbp
      have hm := mul_le_mul_of_nonneg_left hbp' (pow_nonneg ha0 k)
      calc
        lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ
            ≤ lpNorm 2 (Z ω) ^ k *
                ((d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ γ) := hm
        _ = (d : ℝ) ^ γ *
              (lpNorm 2 (Z ω) ^ k * lpNorm 2 (Z ω) ^ γ) := by ring
        _ = (d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ ((k : ℝ) + γ) := by
              rw [hpowadd _ ha0]
    have hprod_nonneg : ∀ ω,
        0 ≤ lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ := by
      intro ω
      exact mul_nonneg (pow_nonneg (h_lpNorm_nonneg 2 _) k)
        (Real.rpow_nonneg (h_lpNorm_nonneg p _) γ)
    have hprod_meas : AEStronglyMeasurable
        (fun ω => lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) μ := by
      have hA : Measurable (fun ω => lpNorm 2 (Z ω) ^ k) :=
        ((h_lp2_cont.pow k).measurable.comp hZ)
      have hB : Measurable (fun ω => lpNorm p (Z ω) ^ γ) :=
        (Real.continuous_rpow_const hγ0.le).measurable.comp
          ((h_lp_cont p hp).measurable.comp hZ)
      exact (hA.mul hB).aestronglyMeasurable
    have hprod_int : Integrable
        (fun ω => lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) μ := by
      have hmaj : Integrable (fun ω =>
          (d : ℝ) ^ γ * lpNorm 2 (Z ω) ^ ((k : ℝ) + γ)) μ :=
        hMZ.const_mul ((d : ℝ) ^ γ)
      refine MeasureTheory.Integrable.mono' hmaj hprod_meas ?_
      filter_upwards with ω
      have hω := hprod_bound ω
      have hn := hprod_nonneg ω
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact hω
    have hRint : Integrable R μ := by
      have hmajR : Integrable (fun ω =>
          C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ)) μ :=
        hprod_int.const_mul C
      refine MeasureTheory.Integrable.mono' hmajR hRmeas.aestronglyMeasurable ?_
      filter_upwards with ω
      have hb := hRbound ω
      rw [Real.norm_eq_abs]
      exact hb
    refine ⟨hRmeas, hRint, ?_⟩
    have hCint : Integrable (fun ω =>
        C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ)) μ :=
      hprod_int.const_mul C
    have h1 : (∫ ω, |R ω| ∂μ) ≤
        ∫ ω, C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) ∂μ := by
      apply MeasureTheory.integral_mono_ae hRint.abs hCint
      filter_upwards with ω
      exact hRbound ω
    have h2 : (∫ ω, C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) ∂μ) =
        C * ∫ ω, lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ ∂μ := by
      exact MeasureTheory.integral_const_mul _ _
    calc
      |∫ ω, R ω ∂μ| ≤ ∫ ω, |R ω| ∂μ := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * (lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ) ∂μ := h1
      _ = C * ∫ ω, lpNorm 2 (Z ω) ^ k * lpNorm p (Z ω) ^ γ ∂μ := h2
  have hRXp := h_rem X Θ_X hX hΘXm hΘXb hMX
  have hRYp := h_rem Y Θ_Y hY hΘYm hΘYb hMY
  have hRXm : Measurable RX := hRXp.1
  have hRXint : Integrable RX μ := hRXp.2.1
  have hRXineq : |∫ ω, RX ω ∂μ| ≤
      (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
        (∫ ω, lpNorm 2 (X ω) ^ k * lpNorm p (X ω) ^ γ ∂μ) := hRXp.2.2
  have hRYm : Measurable RY := hRYp.1
  have hRYint : Integrable RY μ := hRYp.2.1
  have hRYineq : |∫ ω, RY ω ∂μ| ≤
      (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
        (∫ ω, lpNorm 2 (Y ω) ^ k * lpNorm p (Y ω) ^ γ ∂μ) := hRYp.2.2
  refine ⟨Θ_X, Θ_Y, hΘXm, hΘYm, hΘXb, hΘYb, hΘ0, ?_⟩
  dsimp only
  exact ⟨hIdX, hIdY, hRXm, hRYm, hRXint, hRYint, hRXineq, hRYineq⟩
  /- @proof-region region.target-node.session.275eedf30b564603 end -/

end Statlib.Imported

