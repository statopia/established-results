import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_2484035856_4ecf01d0_3a98ba03
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3158111677_d387f4dd_f808d871
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d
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
theorem smooth_derivative_increment_combination_bound_d72facc2 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η : ℝ) (hη : 0 < η)
    (σ : ℝ) (hσ : 0 < σ)
    (q : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x h : Fin d → ℝ)
    (c : (Fin d → ℕ) → ℝ),
    |multiSum q (fun (α : Fin d → ℕ) =>
        let n : ℕ := ∑ j : Fin d, α j;
        let D : (Fin d → ℝ) → ℝ := fun u =>
          (multiFact α / (Nat.factorial n : ℝ)) *
            ∑ v : (Fin n → Fin d),
              if (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
                iteratedFDeriv ℝ n (fSmooth A p η σ) u
                  (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
              else 0;
        c α * (D (x + h) - D x))| ≤
      (lpNorm p h ^ γ / (σ ^ q * η ^ γ)) *
        Real.sqrt (multiSum q (fun (α : Fin d → ℕ) => multiFact α * (c α) ^ 2)) := by
  /- @proof-region region.target-node.session.b8006192900724e9 begin -/
  intro d hd A hA p hp η hη σ hσ q γ hγ0 hγ1 x h c
  have testh : ∀ (B : Set (Fin d → ℝ)) (u : Fin d → ℝ),
      distSet p B u =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p B u := by
    intro B u
    unfold distSet PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
    rfl
  have hSE : strictEnlarge A p η =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η := by
    unfold strictEnlarge PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
    rfl
  have testf : ∀ u : Fin d → ℝ, fSmooth A p η σ u =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
        A p η σ u := by
    intro u
    unfold fSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
    unfold gSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    simp only [testh, hSE, max_comm]
  have testg : ∀ u : Fin d → ℝ, gSmooth A p η u =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η u := by
    intro u
    unfold gSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    simp only [testh, hSE, max_comm]
  have testmf : ∀ α : Fin d → ℕ,
      multiFact α =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α := by
    intro α
    unfold multiFact PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact
    rfl
  have testmH : ∀ (α : Fin d → ℕ) (z : Fin d → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiHermite α z =
        ∏ j : Fin d, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j) := by
    intro α z
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiHermite
    rfl
  have hpaper :=
    PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
      d hd A hA p hp η σ hη hσ
  have testmO : ∀ α : Fin d → ℕ,
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
        ∑ j : Fin d, α j := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder
    rfl
  obtain ⟨hcontSF, hderivSF, hboundSF, hindSF⟩ := hpaper
  have hfun : fSmooth A p η σ =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ :=
    funext testf
  have hcontF : ContDiff ℝ ⊤ (fSmooth A p η σ) := by
    simpa only [hfun] using hcontSF
  have hderivF : ∀ (α : Fin d → ℕ) (u : Fin d → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
          α (fSmooth A p η σ) u =
        (σ ^ (∑ j : Fin d, α j))⁻¹ *
          ∫ z : Fin d → ℝ, gSmooth A p η (u + σ • z) *
            (∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j))
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro α u
    have hstep := hderivSF α u
    simpa only [hfun, testg, testmH, testmO] using hstep
  have hinc : ∀ (u h' : Fin d → ℝ),
      |gSmooth A p η (u + h') - gSmooth A p η u| ≤ lpNorm p h' ^ γ / η ^ γ :=
    fun u h' => g_smooth_increment_bound_d387f4dd d hd A p hp η hη γ hγ0 hγ1 u h'
  have hcontAt : ∀ u : Fin d → ℝ, ContDiffAt ℝ ⊤ (fSmooth A p η σ) u :=
    fun u => hcontF.contDiffAt
  have hiterCont : ∀ n : ℕ, ContDiff ℝ ⊤ (iteratedFDeriv ℝ n (fSmooth A p η σ)) := by
    intro n
    induction n with
    | zero =>
        have h0 : iteratedFDeriv ℝ 0 (fSmooth A p η σ) =
            (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ).symm ∘ (fSmooth A p η σ) := by
          funext u
          apply (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ).injective
          simp only [Function.comp_apply, continuousMultilinearCurryFin0_apply,
            LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_zero_apply]
        rw [h0]
        exact (LinearIsometryEquiv.contDiff
          (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ).symm).comp hcontF
    | succ n ih =>
        rw [iteratedFDeriv_succ_eq_comp_left]
        exact (LinearIsometryEquiv.contDiff
          (continuousMultilinearCurryLeftEquiv ℝ (n := n)
            (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ).symm).comp (ih.fderiv_right (by simp))
  have heval_fderiv : ∀ (n : ℕ) (m : Fin n → (Fin d → ℝ)) (u v : Fin d → ℝ),
      fderiv ℝ (fun y => iteratedFDeriv ℝ n (fSmooth A p η σ) y m) u v =
        (fderiv ℝ (iteratedFDeriv ℝ n (fSmooth A p η σ)) u v) m := by
    intro n m u v
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ m
    have hf : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fSmooth A p η σ)) u :=
      ContDiffAt.differentiableAt ((hiterCont n).contDiffAt) (by simp)
    have hcomp : fderiv ℝ ((⇑L) ∘ iteratedFDeriv ℝ n (fSmooth A p η σ)) u =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ n (fSmooth A p η σ)) u) := by
      rw [fderiv_comp u L.differentiableAt hf, L.fderiv]
    have hfun : (fun y => iteratedFDeriv ℝ n (fSmooth A p η σ) y m) =
        (⇑L) ∘ iteratedFDeriv ℝ n (fSmooth A p η σ) := rfl
    rw [hfun, hcomp, ContinuousLinearMap.comp_apply]
    rfl
  have hiterCoord_append : ∀ (L : List (Fin d)) (j : Fin d) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          (L ++ [j]) g =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            L g) := by
    intro L
    induction L with
    | nil =>
        intro j g
        rfl
    | cons a rest ih =>
        intro j g
        rw [List.cons_append]
        change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            (rest ++ [j])
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv a g) =
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
              (a :: rest) g)
        rw [ih j (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv a g)]
        rfl
  have hcoord_cont : ∀ (j : Fin d) (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g →
      ContDiff ℝ ⊤ (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) := by
    intro j g hg
    have hfder : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right (by simp)
    let eval : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have heval : ContDiff ℝ ⊤ (⇑eval) := ContinuousLinearMap.contDiff eval
    have hcomp : ContDiff ℝ ⊤ (⇑eval ∘ fderiv ℝ g) := heval.comp hfder
    simpa [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv, eval] using hcomp
  have hcoord_iterated : ∀ (n : ℕ) (j : Fin d) (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g →
      ∀ (u : Fin d → ℝ) (m : Fin n → (Fin d → ℝ)),
        iteratedFDeriv ℝ n
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) u m =
          iteratedFDeriv ℝ (n + 1) g u (Fin.snoc m (Pi.single j 1)) := by
    intro n j g hg u m
    let eval : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have hfder : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hfun : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g =
        ⇑eval ∘ fderiv ℝ g := by
      funext y
      simp [eval, PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv]
    have hcomp : iteratedFDeriv ℝ n (⇑eval ∘ fderiv ℝ g) u =
        eval.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) u) :=
      ContinuousLinearMap.iteratedFDeriv_comp_left
        (𝕜 := ℝ) (x := u) (n := ⊤) (f := fderiv ℝ g) eval hfder.contDiffAt
        (i := n) (by simp)
    have h1 : iteratedFDeriv ℝ n
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) u m =
        (eval.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) u)) m := by
      rw [hfun]
      exact congrArg (fun T => T m) hcomp
    rw [h1]
    have h2 : (eval.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) u)) m =
        (iteratedFDeriv ℝ n (fderiv ℝ g) u m) (Pi.single j 1) := by
      rfl
    rw [h2]
    rw [iteratedFDeriv_succ_apply_right]
    simp only [Fin.init_snoc, Fin.snoc_last]
  have hiter_general : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g →
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g =
        fun u => iteratedFDeriv ℝ L.length g u
          (fun s : Fin L.length => Pi.single (L.get (Fin.rev s)) (1 : ℝ)) := by
    intro L
    induction L with
    | nil =>
        intro g hg
        funext u
        exact (iteratedFDeriv_zero_apply (f := g) (x := u) _).symm
    | cons j rest ih =>
        intro g hg
        funext u
        change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          rest
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) u = _
        rw [ih (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
          (hcoord_cont j g hg)]
        let m : Fin rest.length → (Fin d → ℝ) :=
          fun t => Pi.single (rest.get (Fin.rev t)) (1 : ℝ)
        change iteratedFDeriv ℝ rest.length
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) u m = _
        rw [hcoord_iterated rest.length j g hg u m]
        have hvec : Fin.snoc m (Pi.single j 1) =
            fun s : Fin (rest.length + 1) =>
              (Pi.single ((j :: rest).get (Fin.rev s)) (1 : ℝ) : Fin d → ℝ) := by
          funext s
          refine Fin.lastCases ?_ ?_ s
          · rw [Fin.snoc_last, Fin.rev_last, List.get_cons_zero]
          · intro t
            rw [Fin.snoc_castSucc, Fin.rev_castSucc]
            dsimp [m]
        rw [hvec]
        rfl
  have hiterated_cast : ∀ {m n : ℕ} (hmn : m = n) (g : (Fin d → ℝ) → ℝ)
      (u : Fin d → ℝ) (v : Fin n → (Fin d → ℝ)),
      iteratedFDeriv ℝ m g u (v ∘ Fin.cast hmn) = iteratedFDeriv ℝ n g u v := by
    intro m n hmn g u v
    subst hmn
    rfl
  have hperm_of_counts : ∀ (n : ℕ) (v w : Fin n → Fin d),
      (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) =
        (∑ s : Fin n, if w s = j then (1 : ℕ) else 0)) →
      ∃ σ : Equiv.Perm (Fin n), ∀ s : Fin n, v (σ s) = w s := by
    intro n v w hcount
    have hcard : ∀ j : Fin d,
        Fintype.card {s : Fin n // w s = j} = Fintype.card {s : Fin n // v s = j} := by
      intro j
      rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
      simpa using (hcount j).symm
    let eFib : ∀ j : Fin d, {s : Fin n // w s = j} ≃ {s : Fin n // v s = j} :=
      fun j => Fintype.equivOfCardEq (hcard j)
    let eSig : (Σ j : Fin d, {s : Fin n // w s = j}) ≃
        (Σ j : Fin d, {s : Fin n // v s = j}) :=
      Equiv.sigmaCongrRight eFib
    let fibEquiv : ∀ (z : Fin n → Fin d),
        (Σ j : Fin d, {s : Fin n // z s = j}) ≃ Fin n := fun z =>
      { toFun := fun p => p.2.1
        invFun := fun s => ⟨z s, ⟨s, rfl⟩⟩
        left_inv := by
          rintro ⟨j, ⟨s, hs⟩⟩
          cases hs
          rfl
        right_inv := by
          intro s
          rfl }
    let σ : Fin n ≃ Fin n := (fibEquiv w).symm.trans (eSig.trans (fibEquiv v))
    refine ⟨σ, ?_⟩
    intro s
    simpa [σ, eSig, fibEquiv] using (eFib (w s) ⟨s, rfl⟩).2
  have hsum_count : ∀ (n : ℕ) (f : Fin n → Fin d) (j : Fin d),
      (∑ s : Fin n, if f s = j then (1 : ℕ) else 0) = List.count j (List.ofFn f) := by
    intro n
    induction n with
    | zero =>
        intro f j
        simp [List.ofFn_zero]
    | succ n ih =>
        intro f j
        rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons, ih (fun i => f i.succ) j]
        simp only [Nat.add_comm]
        simp [beq_iff_eq]
  have hcount_multiWord : ∀ (α : Fin d → ℕ) (j : Fin d),
      List.count j
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α) =
        α j := by
    intro α j
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
    rw [List.count_flatMap]
    simp only [Function.comp_def, List.count_replicate]
    rw [← List.sum_toFinset
      (fun a : Fin d => if (a == j) = true then α a else 0) (List.nodup_finRange d),
      List.toFinset_finRange]
    simp [beq_iff_eq]
  have hofFn_revget : ∀ (L : List (Fin d)) (n : ℕ) (hlen : L.length = n),
      List.ofFn (fun s : Fin n => L.get (Fin.rev (Fin.cast hlen.symm s))) = L.reverse := by
    intro L n hlen
    have hrev : L.reverse.length = n := by rw [List.length_reverse, hlen]
    have hf : (fun s : Fin n => L.get (Fin.rev (Fin.cast hlen.symm s))) =
        fun s : Fin n => L.reverse.get (Fin.cast hrev.symm s) := by
      funext s
      have hs : s.val < L.length := by rw [hlen]; exact s.isLt
      have hn' : L.length - 1 - ↑(Fin.cast hrev.symm s) < L.length := by
        simp only [Fin.val_cast]; omega
      rw [List.get_reverse' L (Fin.cast hrev.symm s) hn']
      have hidx : Fin.rev (Fin.cast hlen.symm s) =
          (⟨L.length - 1 - ↑(Fin.cast hrev.symm s), hn'⟩ : Fin L.length) := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      rw [hidx]
    rw [hf]
    have hcongr := List.ofFn_congr hrev (fun i : Fin L.reverse.length => L.reverse.get i)
    rw [← hcongr]
    exact List.ofFn_get L.reverse
  have hD_eq : ∀ (α : Fin d → ℕ) (u : Fin d → ℝ),
      (let n : ℕ := ∑ j : Fin d, α j;
        (multiFact α / (Nat.factorial n : ℝ)) *
          ∑ v : (Fin n → Fin d),
            if (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
              iteratedFDeriv ℝ n (fSmooth A p η σ) u
                (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
            else 0) =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
          α (fSmooth A p η σ) u := by
    intro α u
    let n : ℕ := ∑ j : Fin d, α j
    have hlen : (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length =
        ∑ j : Fin d, α j := by
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
      simp only [List.length_flatMap, List.length_replicate]
      rw [← List.sum_toFinset (fun a : Fin d => α a) (List.nodup_finRange d),
        List.toFinset_finRange]
    let L := PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α
    let w : Fin n → Fin d := fun s => L.get (Fin.rev (Fin.cast hlen.symm s))
    have hcount_w : ∀ j : Fin d,
        (∑ s : Fin n, if w s = j then (1 : ℕ) else 0) = α j := by
      intro j
      rw [hsum_count n w j, hofFn_revget L n hlen, List.count_reverse,
        hcount_multiWord α j]
    have hbasis_pi : ∀ (v : Fin n → Fin d),
        (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0) =
          (fun s : Fin n => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ)) := by
      intro v
      funext s j
      simp [Pi.single_apply]
    have hiter_w :
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            L (fSmooth A p η σ) u =
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) := by
      have hL := congrFun (hiter_general L (fSmooth A p η σ) hcontF) u
      have harg : (fun s : Fin L.length =>
            (Pi.single (w (Fin.cast hlen s)) (1 : ℝ) : Fin d → ℝ)) =
          fun s : Fin L.length =>
            (Pi.single (L.get (Fin.rev s)) (1 : ℝ) : Fin d → ℝ) := by
        funext s
        congr 1
      calc
        _ = iteratedFDeriv ℝ L.length (fSmooth A p η σ) u
              (fun s : Fin L.length =>
                (Pi.single (L.get (Fin.rev s)) (1 : ℝ) : Fin d → ℝ)) := hL
        _ = iteratedFDeriv ℝ L.length (fSmooth A p η σ) u
              ((fun s : Fin n =>
                (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) ∘ Fin.cast hlen) := by
              rw [← harg]
              rfl
        _ = _ := hiterated_cast hlen (fSmooth A p η σ) u
              (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ))
    have hmulti :
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) u =
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) := by
      change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          L (fSmooth A p η σ) u = _
      exact hiter_w
    have hfac : ∀ v : Fin n → Fin d,
        (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) →
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0) =
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) := by
      intro v hv
      have hvcount : ∀ j : Fin d,
          (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) =
            (∑ s : Fin n, if w s = j then (1 : ℕ) else 0) := by
        intro j
        rw [hv j, hcount_w j]
      obtain ⟨π, hπ⟩ := hperm_of_counts n v w hvcount
      rw [hbasis_pi v]
      have hsym := ContDiffAt.iteratedFDeriv_comp_perm
        (𝕜 := ℝ) (f := fSmooth A p η σ) (x := u) (hcontAt u)
        (fun s : Fin n => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ)) π
      have hcomp : (fun s : Fin n =>
            (Pi.single (v s) (1 : ℝ) : Fin d → ℝ)) ∘ π =
          fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ) := by
        funext s
        rw [Function.comp_apply, hπ s]
      rw [hcomp] at hsym
      exact hsym.symm
    have hsum_const :
        (∑ v : (Fin n → Fin d),
          if (∀ j : Fin d,
                (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
            iteratedFDeriv ℝ n (fSmooth A p η σ) u
              (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
          else 0) =
        ((Finset.univ.filter (fun v : Fin n → Fin d =>
            ∀ j : Fin d,
              (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j)).card : ℝ) *
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) := by
      let Q : (Fin n → Fin d) → Prop := fun v =>
        ∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j
      change (∑ v : (Fin n → Fin d),
          if Q v then iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
          else 0) =
        ((Finset.univ.filter Q).card : ℝ) *
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ))
      rw [← Finset.sum_filter]
      trans (∑ _v ∈ Finset.univ.filter Q,
          iteratedFDeriv ℝ n (fSmooth A p η σ) u
            (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)))
      · refine Finset.sum_congr rfl ?_
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hfac v hv
      · simp [Finset.sum_const, nsmul_eq_mul]
    classical
    let Q : (Fin n → Fin d) → Prop := fun v =>
      ∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j
    let Ssub := {v : Fin n → Fin d // Q v}
    let Stab := {π : Equiv.Perm (Fin n) // w ∘ π = w}
    let Φ : Equiv.Perm (Fin n) → Ssub := fun τ =>
      ⟨w ∘ τ, by
        intro j
        rw [← hcount_w j]
        exact Fintype.sum_equiv τ
          (fun s : Fin n => if w (τ s) = j then (1 : ℕ) else 0)
          (fun s : Fin n => if w s = j then (1 : ℕ) else 0)
          (fun _ => rfl)⟩
    have hfilter_card : (Finset.univ.filter Q).card = Fintype.card Ssub := by
      simpa [Ssub] using
        (Fintype.card_subtype (α := Fin n → Fin d) Q).symm
    have hcover : ∀ y : Ssub, ∃ τ : Equiv.Perm (Fin n), w ∘ τ = y.1 := by
      intro y
      have hycounts : ∀ j : Fin d,
          (∑ s : Fin n, if y.1 s = j then (1 : ℕ) else 0) =
            (∑ s : Fin n, if w s = j then (1 : ℕ) else 0) := by
        intro j
        rw [y.2 j, hcount_w j]
      obtain ⟨π, hπ⟩ := hperm_of_counts n y.1 w hycounts
      refine ⟨π.symm, ?_⟩
      funext s
      have h := hπ (π.symm s)
      simpa using h.symm
    have hfiber_card : ∀ y : Ssub,
        Fintype.card {τ : Equiv.Perm (Fin n) // Φ τ = y} =
          Fintype.card Stab := by
      intro y
      let σ0 := Classical.choose (hcover y)
      have hσ0 : w ∘ σ0 = y.1 := Classical.choose_spec (hcover y)
      let e : {τ : Equiv.Perm (Fin n) // Φ τ = y} ≃ Stab :=
        { toFun := fun τ =>
            ⟨σ0.symm.trans τ.1, by
              funext u
              have hτval : w ∘ τ.1 = y.1 := congrArg Subtype.val τ.2
              calc
                w ((σ0.symm.trans τ.1) u) = (w ∘ τ.1) (σ0.symm u) := rfl
                _ = y.1 (σ0.symm u) := by rw [hτval]
                _ = w u := by
                  have h := congrFun hσ0 (σ0.symm u)
                  simpa using h.symm⟩
          invFun := fun π =>
            ⟨σ0.trans π.1, by
              apply Subtype.ext
              funext u
              have hπu : w (π.1 (σ0 u)) = w (σ0 u) := by
                simpa using congrFun π.2 (σ0 u)
              have hσu : w (σ0 u) = y.1 u := by
                simpa using congrFun hσ0 u
              exact hπu.trans hσu⟩
          left_inv := fun τ => by
            apply Subtype.ext
            ext u
            simp [Equiv.trans_apply]
          right_inv := fun π => by
            apply Subtype.ext
            ext u
            simp [Equiv.trans_apply] }
      exact Fintype.card_congr e
    have hPerm_card : Nat.factorial n = Fintype.card Ssub * Fintype.card Stab := by
      let eSigma : Equiv.Perm (Fin n) ≃
          Sigma (fun y : Ssub => {τ : Equiv.Perm (Fin n) // Φ τ = y}) :=
        { toFun := fun τ => ⟨Φ τ, τ, rfl⟩
          invFun := fun p => p.2.1
          left_inv := fun τ => rfl
          right_inv := by
            rintro ⟨y, τ, rfl⟩
            rfl }
      have h1 : Fintype.card (Equiv.Perm (Fin n)) =
          ∑ y : Ssub, Fintype.card {τ : Equiv.Perm (Fin n) // Φ τ = y} := by
        rw [Fintype.card_congr eSigma, Fintype.card_sigma]
      have hperm : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
        simpa using (Fintype.card_perm (α := Fin n))
      rw [← hperm, h1]
      have hsumfib : (∑ y : Ssub,
          Fintype.card {τ : Equiv.Perm (Fin n) // Φ τ = y}) =
          ∑ _y : Ssub, Fintype.card Stab := by
        refine Finset.sum_congr rfl ?_
        intro y hy
        exact hfiber_card y
      rw [hsumfib]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hStab_card : Fintype.card Stab = ∏ j : Fin d, Nat.factorial (α j) := by
      let fibEquiv : Sigma (fun j : Fin d => {s : Fin n // w s = j}) ≃ Fin n :=
        { toFun := fun p => p.2.1
          invFun := fun s => ⟨w s, ⟨s, rfl⟩⟩
          left_inv := by
            rintro ⟨j, ⟨s, hs⟩⟩
            cases hs
            rfl
          right_inv := fun s => rfl }
      let stabEquiv : Stab ≃
          ((j : Fin d) → Equiv.Perm {s : Fin n // w s = j}) :=
        { toFun := fun π =>
            fun j =>
              { toFun := fun s =>
                  ⟨π.1 s.1, by
                    have h := congrFun π.2 s.1
                    rw [Function.comp_apply] at h
                    rw [h, s.2]⟩
                invFun := fun s =>
                  ⟨π.1.symm s.1, by
                    have h := congrFun π.2 (π.1.symm s.1)
                    rw [Function.comp_apply] at h
                    simpa [s.2] using h.symm⟩
                left_inv := fun s => Subtype.ext (by simp)
                right_inv := fun s => Subtype.ext (by simp) }
          invFun := fun e =>
            let sigmaE : Sigma (fun j : Fin d => {s : Fin n // w s = j}) ≃
                Sigma (fun j : Fin d => {s : Fin n // w s = j}) :=
              { toFun := fun p => ⟨p.1, e p.1 p.2⟩
                invFun := fun p => ⟨p.1, (e p.1).symm p.2⟩
                left_inv := by rintro ⟨j, s⟩; simp
                right_inv := by rintro ⟨j, s⟩; simp }
            let π : Equiv.Perm (Fin n) :=
              (fibEquiv).symm.trans (sigmaE.trans fibEquiv)
            ⟨π, by
              funext u
              simpa [π, fibEquiv, sigmaE] using
                (e (w u) ⟨u, rfl⟩).2⟩
          left_inv := fun π => by
            apply Subtype.ext
            ext u
            rfl
          right_inv := fun e => by
            funext j
            apply Equiv.ext
            rintro ⟨s, hs⟩
            cases hs
            rfl }
      rw [Fintype.card_congr stabEquiv, Fintype.card_pi]
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype]
      rw [Finset.card_filter]
      simpa using hcount_w j
    have hmul : (∏ j : Fin d, Nat.factorial (α j)) *
        Fintype.card Ssub = Nat.factorial n := by
      rw [mul_comm, ← hStab_card, hPerm_card]
    have hMpos : 0 < ∏ j : Fin d, Nat.factorial (α j) := by positivity
    have hspec := Nat.multinomial_spec (s := Finset.univ) (f := α)
    have hspec' : (∏ j : Fin d, Nat.factorial (α j)) *
        Nat.multinomial Finset.univ α = Nat.factorial n := by
      simpa [n] using hspec
    have hcard_S : Fintype.card Ssub = Nat.multinomial Finset.univ α := by
      exact Nat.eq_of_mul_eq_mul_left hMpos (hmul.trans hspec'.symm)
    have hMreal : multiFact α = ((∏ j : Fin d, Nat.factorial (α j) : ℕ) : ℝ) := by
      simp [multiFact]
    have hmulR : ((∏ j : Fin d, Nat.factorial (α j) : ℕ) : ℝ) *
        (Fintype.card Ssub : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hmul
    have hcoef : (multiFact α / (Nat.factorial n : ℝ)) *
        ((Finset.univ.filter Q).card : ℝ) = 1 := by
      rw [hMreal, hfilter_card, hcard_S]
      calc
        ((∏ j : Fin d, Nat.factorial (α j) : ℕ) : ℝ) /
              (Nat.factorial n : ℝ) *
            (Nat.multinomial Finset.univ α : ℝ) =
          (((∏ j : Fin d, Nat.factorial (α j) : ℕ) : ℝ) *
              (Nat.multinomial Finset.univ α : ℝ)) / (Nat.factorial n : ℝ) := by ring
        _ = (Nat.factorial n : ℝ) / (Nat.factorial n : ℝ) := by
          rw [← hcard_S, hmulR]
        _ = 1 := by
          have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
          exact div_self hn
    change (multiFact α / (Nat.factorial n : ℝ)) *
        (∑ v : (Fin n → Fin d),
          if (∀ j : Fin d,
                (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
            iteratedFDeriv ℝ n (fSmooth A p η σ) u
              (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
          else 0) =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
          α (fSmooth A p η σ) u
    rw [hsum_const, hmulti]
    calc
      (multiFact α / (Nat.factorial n : ℝ)) *
          (((Finset.univ.filter Q).card : ℝ) *
            iteratedFDeriv ℝ n (fSmooth A p η σ) u
              (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ))) =
        ((multiFact α / (Nat.factorial n : ℝ)) *
          ((Finset.univ.filter Q).card : ℝ)) *
            iteratedFDeriv ℝ n (fSmooth A p η σ) u
              (fun s : Fin n => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) := by ring
      _ = _ := by rw [hcoef, one_mul]
  let μ := StatFoundation.RandomVariable.Gaussian.standardPi d
  obtain ⟨hIntH, hIntX, _, _, hIncInt⟩ :=
    gaussian_increment_hermite_integral_bound_4ecf01d0
      d hd A hA p hp η σ hη hσ q γ hγ0 hγ1 x h c
  have hDtarget_eq :
      multiSum q (fun α : Fin d → ℕ =>
        let n : ℕ := ∑ j : Fin d, α j;
        let D : (Fin d → ℝ) → ℝ := fun u =>
          (multiFact α / (Nat.factorial n : ℝ)) *
            ∑ v : (Fin n → Fin d),
              if (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
                iteratedFDeriv ℝ n (fSmooth A p η σ) u
                  (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
              else 0;
        c α * (D (x + h) - D x)) =
      multiSum q (fun α : Fin d → ℕ => c α *
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) (x + h) -
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) x)) := by
    unfold multiSum
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hb : (∑ j : Fin d, (β j : ℕ)) = q
    · simp only [hb, if_true]
      have h1 := hD_eq (fun j : Fin d => (β j : ℕ)) (x + h)
      have h0 := hD_eq (fun j : Fin d => (β j : ℕ)) x
      simpa only [hb] using
        congrArg₂ (fun A B => c (fun j : Fin d => (β j : ℕ)) * (A - B)) h1 h0
    · simp only [hb, if_false]
  have hderiv_comb :
      multiSum q (fun α : Fin d → ℕ => c α *
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) (x + h) -
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) x)) =
      (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ,
        (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
          multiSum q (fun α : Fin d → ℕ =>
            c α * ∏ j : Fin d,
              StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j))
        ∂μ := by
    let αβ : (Fin d → Fin (q + 1)) → (Fin d → ℕ) := fun β j => (β j : ℕ)
    let F : (Fin d → Fin (q + 1)) → (Fin d → ℝ) → ℝ := fun β z =>
      if (∑ j : Fin d, (β j : ℕ)) = q then
        c (αβ β) *
          ((gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
            ∏ j : Fin d,
              StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j))
      else 0
    have hF_int : ∀ β : Fin d → Fin (q + 1), Integrable (F β) μ := by
      intro β
      by_cases hb : (∑ j : Fin d, (β j : ℕ)) = q
      · have hdiff : Integrable (fun z : Fin d → ℝ =>
            (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
              ∏ j : Fin d,
                StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) μ := by
          simpa only [sub_mul] using (hIntH (αβ β)).sub (hIntX (αβ β))
        simpa [F, hb] using hdiff.const_mul (c (αβ β))
      · simp [F, hb]
    have hIntSum :
        (∫ z : Fin d → ℝ, (∑ β : Fin d → Fin (q + 1), F β z) ∂μ) =
          ∑ β : Fin d → Fin (q + 1), ∫ z : Fin d → ℝ, F β z ∂μ :=
      integral_finset_sum Finset.univ (fun β _ => hF_int β)
    have hsumF : ∀ z : Fin d → ℝ,
        (∑ β : Fin d → Fin (q + 1), F β z) =
        (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
          multiSum q (fun α : Fin d → ℕ =>
            c α * ∏ j : Fin d,
              StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)) := by
      intro z
      unfold multiSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro β hβmem
      by_cases hb : (∑ j : Fin d, (β j : ℕ)) = q
      · simp only [F, αβ, hb, if_true]
        ring
      · simp [F, hb]
    have hterm : ∀ β : Fin d → Fin (q + 1),
        (if (∑ j : Fin d, (β j : ℕ)) = q then
          c (αβ β) *
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                (αβ β) (fSmooth A p η σ) (x + h) -
              PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                (αβ β) (fSmooth A p η σ) x)
         else 0) =
        (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, F β z ∂μ := by
      intro β
      by_cases hb : (∑ j : Fin d, (β j : ℕ)) = q
      · rw [if_pos hb]
        have hFβ : F β = fun z : Fin d → ℝ => c (αβ β) *
            (gSmooth A p η ((x + h) + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) -
              gSmooth A p η (x + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j))) := by
          funext z
          simp only [F, hb, if_true, sub_mul]
        have hIntβ : ∫ z : Fin d → ℝ, F β z ∂μ = c (αβ β) *
            ((∫ z : Fin d → ℝ, gSmooth A p η ((x + h) + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ) -
              (∫ z : Fin d → ℝ, gSmooth A p η (x + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ)) := by
          rw [hFβ, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_sub (hIntH (αβ β)) (hIntX (αβ β))]
        have hexp : ∑ j : Fin d, αβ β j = q := by simpa [αβ] using hb
        have hIh :
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                (αβ β) (fSmooth A p η σ) (x + h) =
              (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, gSmooth A p η ((x + h) + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ := by
          rw [hderivF (αβ β) (x + h), hexp]
        have hIx :
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                (αβ β) (fSmooth A p η σ) x =
              (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, gSmooth A p η (x + σ • z) *
                (∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ := by
          rw [hderivF (αβ β) x, hexp]
        calc
          c (αβ β) *
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                  (αβ β) (fSmooth A p η σ) (x + h) -
                PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                  (αβ β) (fSmooth A p η σ) x) =
              c (αβ β) * (((σ ^ q)⁻¹ *
                ∫ z : Fin d → ℝ, gSmooth A p η ((x + h) + σ • z) *
                  (∏ j : Fin d,
                    StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ) -
                ((σ ^ q)⁻¹ *
                ∫ z : Fin d → ℝ, gSmooth A p η (x + σ • z) *
                  (∏ j : Fin d,
                    StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ)) := by
                rw [hIh, hIx]
          _ = (σ ^ q)⁻¹ * (c (αβ β) *
                ((∫ z : Fin d → ℝ, gSmooth A p η ((x + h) + σ • z) *
                  (∏ j : Fin d,
                    StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ) -
                 (∫ z : Fin d → ℝ, gSmooth A p η (x + σ • z) *
                  (∏ j : Fin d,
                    StatFoundation.RandomVariable.Gaussian.hermite_eval ((αβ β) j) (z j)) ∂μ))) := by
                ring
          _ = (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, F β z ∂μ := by rw [hIntβ]
      · rw [if_neg hb]
        have hFzero : F β = fun _ : Fin d → ℝ => (0 : ℝ) := by
          funext z
          simp [F, hb]
        rw [hFzero]
        simp
    have hintsumF :
        (∫ z : Fin d → ℝ, (∑ β : Fin d → Fin (q + 1), F β z) ∂μ) =
        ∫ z : Fin d → ℝ,
          (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
            multiSum q (fun α : Fin d → ℕ =>
              c α * ∏ j : Fin d,
                StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      exact hsumF z
    calc
      multiSum q (fun α : Fin d → ℕ => c α *
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) (x + h) -
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) x)) =
          ∑ β : Fin d → Fin (q + 1),
            if (∑ j : Fin d, (β j : ℕ)) = q then
              c (αβ β) *
                (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                    (αβ β) (fSmooth A p η σ) (x + h) -
                  PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
                    (αβ β) (fSmooth A p η σ) x)
            else 0 := by
          unfold multiSum
          rfl
      _ = ∑ β : Fin d → Fin (q + 1), (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, F β z ∂μ := by
          refine Finset.sum_congr rfl ?_
          intro β hβmem
          exact hterm β
      _ = (σ ^ q)⁻¹ * ∑ β : Fin d → Fin (q + 1), ∫ z : Fin d → ℝ, F β z ∂μ := by
          rw [← Finset.mul_sum]
      _ = (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, (∑ β : Fin d → Fin (q + 1), F β z) ∂μ := by
          rw [hIntSum]
      _ = (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ,
            (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
              multiSum q (fun α : Fin d → ℕ =>
                c α * ∏ j : Fin d,
                  StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)) ∂μ := by
          rw [hintsumF]
  have hσq : 0 < σ ^ q := pow_pos hσ q
  calc
    |multiSum q (fun α : Fin d → ℕ =>
        let n : ℕ := ∑ j : Fin d, α j;
        let D : (Fin d → ℝ) → ℝ := fun u =>
          (multiFact α / (Nat.factorial n : ℝ)) *
            ∑ v : (Fin n → Fin d),
              if (∀ j : Fin d, (∑ s : Fin n, if v s = j then (1 : ℕ) else 0) = α j) then
                iteratedFDeriv ℝ n (fSmooth A p η σ) u
                  (fun s : Fin n => fun j : Fin d => if j = v s then (1 : ℝ) else 0)
              else 0;
        c α * (D (x + h) - D x))| =
      |multiSum q (fun α : Fin d → ℕ => c α *
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) (x + h) -
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α (fSmooth A p η σ) x))| := by rw [hDtarget_eq]
    _ = |(σ ^ q)⁻¹ * ∫ z : Fin d → ℝ,
        (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
          multiSum q (fun α : Fin d → ℕ =>
            c α * ∏ j : Fin d,
              StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)) ∂μ| := by
          rw [hderiv_comb]
    _ = (σ ^ q)⁻¹ * |∫ z : Fin d → ℝ,
        (gSmooth A p η ((x + h) + σ • z) - gSmooth A p η (x + σ • z)) *
          multiSum q (fun α : Fin d → ℕ =>
            c α * ∏ j : Fin d,
              StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)) ∂μ| := by
          rw [abs_mul]
          have hinv : |(σ ^ q)⁻¹| = (σ ^ q)⁻¹ := abs_of_pos (inv_pos.mpr hσq)
          rw [hinv]
    _ ≤ (σ ^ q)⁻¹ * ((lpNorm p h ^ γ / η ^ γ) *
          Real.sqrt (multiSum q (fun α : Fin d → ℕ => multiFact α * (c α) ^ 2))) := by
          have hnonneg : 0 ≤ (σ ^ q)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_left hIncInt hnonneg
    _ = (lpNorm p h ^ γ / (σ ^ q * η ^ γ)) *
          Real.sqrt (multiSum q (fun α : Fin d → ℕ => multiFact α * (c α) ^ 2)) := by
          ring
  /- @proof-region region.target-node.session.b8006192900724e9 end -/

end Statlib.Imported

