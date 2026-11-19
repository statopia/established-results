import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1300468336_6aaa357c_53ffbe77
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1450023507_06e5eaf5_b5139530
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1846549342_b302cf1f_942329f4
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3129725550_ec57136a_be590043
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3329629974_ed80dfcf_ae1048be
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_4040263833_74763853_97a22a6d
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_537712323_9792991f_5300c29b
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_643474518_7de9136e_a705446e
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_36a9184c347446de8caf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_3897af8a9bb44618b9dd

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
theorem statopia_math_node_2474027427_60c35deb : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K)
    (u : ℕ) (hu : 1 ≤ u) (m : ℕ) (hm : m = Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)))
    (b : ℕ) (hb : b = Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1))))
    (M : ℕ) (hM : 1 ≤ M)
    (α : Fin d → ℕ) (hαr : d + 1 ≤ miSum α) (hαu : miSum α ≤ u)
    (τ : Fin d → ℕ) (hτ : τ ∈ vertIdx K d)
    (a : ℝ) (ha : |a| ≤ 1),
    ∃ N : Net d (m * (M + b) + 3),
      N.width ≤ 10 * (d + u) * 2 ^ d ∧
      N.rho ≤ (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ m * |a| * (1 / (K : ℝ)) ^ (miSum α - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        |N.eval x - a * Psi K τ x * miPow (x - xGrid K τ) α| ≤
          |a| * (1 / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ (-(2 * (M : ℤ)))) ∧
      (∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K τ x = 0 → N.eval x = 0) ∧
      (∃ (phi : (Fin (d + u) → ℝ) → ℝ) (e : FeatureIdx d α u ≃ Fin (d + u)),
        phi ∈ SSNN (d + u) (m * (M + b)) (10 * (d + u))
            ((3 * Real.sqrt (2 * Real.exp 1)) ^ m) ∧
          (∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
            0 ≤ phi z ∧ phi z ≤ 1) ∧
          (∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
            (∃ k : Fin (d + u), z k = 0) → phi z = 0) ∧
          (∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
            |phi z - ∏ k : Fin (d + u), z k| ≤
              6 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * ((M + b : ℕ) : ℤ)))) ∧
          (∀ x : Fin d → ℝ,
            N.eval x = a * (1 / (K : ℝ)) ^ (miSum α) *
              ∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
                (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
                  phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k)))) := by
  /- @proof-region region.target-node.session.1bc0baf8a345eb95 begin -/
  intro d hd K hK u hu m hm b hb M hM α hr hαu τ hτ a ha
  have hcast : Nat.ceil (Real.logb 2 (((d + u : ℕ) : ℝ))) = m := hm.symm
  have hsum1 : 1 ≤ miSum α := by omega
  have h2n : 2 ≤ d + u := by omega
  set e : FeatureIdx d α u ≃ Fin (d + u) := Fintype.equivFinOfCardEq (by
    have hcard : Fintype.card (FeatureIdx d α u) =
        d + (miSum α + (u - miSum α)) := by
      simp [Fintype.card_sum, Fintype.card_sigma, miSum]
    have hmain : miSum α + (u - miSum α) = u := by omega
    rw [hcard, hmain]) with hedef
  have hB : 1 ≤ M + b := le_trans hM (Nat.le_add_right M b)
  obtain ⟨phi, hphiSSNN, hphirange, hphizero, hphierr⟩ :=
    statopia_math_node_537712323_9792991f (d + u) (M + b) h2n hB
  have hphiSSNNm : phi ∈ SSNN (d + u) (m * (M + b)) (10 * (d + u))
      ((3 * Real.sqrt (2 * Real.exp 1)) ^ m) := by
    simpa only [← hcast] using hphiSSNN
  obtain ⟨hfnn, Nφ, hNφw, hNφeval, hNφrho3⟩ := hphiSSNNm
  have hΓ3 : (3 * Real.sqrt (2 * Real.exp 1)) ^ m
      ≤ (6 * Real.sqrt (2 * Real.exp 1)) ^ m := by
    have h3 : (0:ℝ) ≤ (3:ℝ) * Real.sqrt (2 * Real.exp 1) := by positivity
    have h2 : (1:ℝ) ≤ 2 ^ m := by
      have hall : ∀ n : ℕ, (1:ℝ) ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ k ih =>
            have hk : (0:ℝ) ≤ (2:ℝ) ^ k := by positivity
            rw [pow_succ]
            nlinarith
      exact hall m
    have h6 : (6:ℝ) * Real.sqrt (2 * Real.exp 1)
        = 2 * ((3:ℝ) * Real.sqrt (2 * Real.exp 1)) := by ring
    calc (3 * Real.sqrt (2 * Real.exp 1)) ^ m
        = 1 * (3 * Real.sqrt (2 * Real.exp 1)) ^ m := (one_mul _).symm
      _ ≤ 2 ^ m * (3 * Real.sqrt (2 * Real.exp 1)) ^ m :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg h3 m)
      _ = (6 * Real.sqrt (2 * Real.exp 1)) ^ m := by
            rw [h6]
            exact (mul_pow (2:ℝ) ((3:ℝ) * Real.sqrt (2 * Real.exp 1)) m).symm
  have hphiSSNN' : phi ∈ SSNN (d + u) (m * (M + b)) (10 * (d + u))
      ((6 * Real.sqrt (2 * Real.exp 1)) ^ m) :=
    ⟨hfnn, Nφ, hNφw, hNφeval, le_trans hNφrho3 hΓ3⟩
  set R : ℝ := 4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m
    with hRdef
  have hbr : ∀ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
      ∃ Nb : Net d (m * (M + b) + 3),
        Nb.eval = (fun x : Fin d → ℝ =>
          phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))) ∧
        Nb.width ≤ 10 * (d + u) ∧ Nb.rho ≤ R := by
    intro eps
    obtain ⟨Nf, hwid, hev, hrange, hssnp⟩ :=
      statopia_math_node_643474518_7de9136e d hd K hK α hsum1 u hαu τ hτ eps
    set Ns : Net d (m * (M + b) + 3) :=
      Net.step Nf.m1 Nf.W1 Nf.b1
        (Net.step Nf.m2 Nf.W2 Nf.b2 (Net.step (d + u) Nf.W3 Nf.b3 Nφ)) with hNs
    have heval : Ns.eval = (fun x : Fin d → ℝ =>
        phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))) := by
      funext x
      have hstep : Ns.eval x = phi (fun k : Fin (d + u) => max (Nf.eval x k) 0) := by
        rw [hNs]
        simp only [Net.eval, hNφeval, Matrix.mulVec]
        rfl
      rw [hstep]
      refine congrArg phi (funext fun k => ?_)
      have h2 : Nf.eval x k = featureVec K α τ u eps x (e.symm k) := congrFun (hev x) k
      have h2 : Nf.eval x k = featureVec K α τ u eps x (e.symm k) := congrFun (hev x) k
      have h3 : 0 ≤ featureVec K α τ u eps x (e.symm k) := h2 ▸ (hrange x k).1
      rw [h2]
      exact le_antisymm (max_le (le_refl _) h3) (le_max_left _ _)
    have hwidth' : Ns.width ≤ 10 * (d + u) := by
      have hm1 : Nf.m1 ≤ 10 * (d + u) :=
        le_trans (le_trans (Nat.le_max_left Nf.m1 (max Nf.m2 (d + u)))
          (Nat.le_max_right d (max Nf.m1 (max Nf.m2 (d + u))))) hwid
      have hm2 : Nf.m2 ≤ 10 * (d + u) :=
        le_trans (le_trans (Nat.le_max_left Nf.m2 (d + u))
          (le_trans (Nat.le_max_right Nf.m1 (max Nf.m2 (d + u)))
            (Nat.le_max_right d (max Nf.m1 (max Nf.m2 (d + u)))))) hwid
      rw [hNs]
      refine Nat.max_le.2 ⟨by omega, ?_⟩
      refine Nat.max_le.2 ⟨hm1, ?_⟩
      refine Nat.max_le.2 ⟨hm2, ?_⟩
      exact hNφw
    refine ⟨Ns, heval, hwidth', ?_⟩
    rw [hRdef, hNs]
    simp only [Net.rho, Net.rhoAux]
    obtain ⟨hssnpAll, hrhoAuxNN⟩ := statopia_math_node_3329629974_ed80dfcf
    set s1 := ssnpNorm (admissibleIdx Nf.W1 Nf.b1) {(Finset.univ : Finset (Fin d))} Nf.W1 with hs1
    set s2 := ssnpNorm (admissibleIdx Nf.W2 Nf.b2) (admissibleIdx Nf.W1 Nf.b1) Nf.W2 with hs2
    set s3 := ssnpNorm (admissibleIdx Nf.W3 Nf.b3) (admissibleIdx Nf.W2 Nf.b2) Nf.W3 with hs3
    set T := Net.rhoAux Nφ (admissibleIdx Nf.W3 Nf.b3) with hT
    have h1 : 0 ≤ s1 :=
      (hssnpAll Nf.m1 d (admissibleIdx Nf.W1 Nf.b1) (admissibleIdx Nf.W1 Nf.b1)
        {(Finset.univ : Finset (Fin d))} {(Finset.univ : Finset (Fin d))} Nf.W1).1
    have h2 : 0 ≤ s2 :=
      (hssnpAll Nf.m2 Nf.m1 (admissibleIdx Nf.W2 Nf.b2) (admissibleIdx Nf.W2 Nf.b2)
        (admissibleIdx Nf.W1 Nf.b1) (admissibleIdx Nf.W1 Nf.b1) Nf.W2).1
    have h3 : 0 ≤ s3 :=
      (hssnpAll (d + u) Nf.m2 (admissibleIdx Nf.W3 Nf.b3) (admissibleIdx Nf.W3 Nf.b3)
        (admissibleIdx Nf.W2 Nf.b2) (admissibleIdx Nf.W2 Nf.b2) Nf.W3).1
    have hP : 0 ≤ Nφ.rho := hrhoAuxNN (d + u) (m * (M + b)) Nφ _
    have hcs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
        (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
      intro ι κ _ _ A x hx
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i, (∑ j, A i j * x j) ^ 2
          ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
            Finset.sum_le_sum (fun i _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x)
        _ = ∑ i, ∑ j, A i j ^ 2 := by simp only [hx, mul_one]
    have hop_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
        0 ≤ opNormSpectral A := by
      intro ι κ _ _ A
      refine Real.sSup_nonneg ?_
      rintro v ⟨x, hx, rfl⟩
      positivity
    have hop_bdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
        BddAbove {v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
          v = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
      intro ι κ _ _ A
      exact ⟨_, fun v hv => by
        obtain ⟨x, hx, rfl⟩ := hv
        exact hcs A x hx⟩
    have hsub_le : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
        (A : Matrix ι κ ℝ) (r : ι' → ι) (c : κ' → κ),
        Function.Injective r → Function.Injective c →
        opNormSpectral (A.submatrix r c) ≤ opNormSpectral A := by
      intro ι κ ι' κ' _ _ _ _ A r c hr hc
      classical
      refine Real.sSup_le (fun v hv => ?_) (hop_nonneg A)
      obtain ⟨y, hy, rfl⟩ := hv
      let x : κ → ℝ := fun j => if h : j ∈ Set.range c then y (Classical.choose h) else 0
      have hxj : ∀ j : κ, j ∉ Set.range c → x j = 0 := by
        intro j hj
        show (if h : j ∈ Set.range c then y (Classical.choose h) else 0) = 0
        split
        · exact absurd ‹j ∈ Set.range c› hj
        · rfl
      have hxc : ∀ j' : κ', x (c j') = y j' := by
        intro j'
        show (if h : c j' ∈ Set.range c then y (Classical.choose h) else 0) = y j'
        split
        · exact congrArg y (hc (Classical.choose_spec ‹c j' ∈ Set.range c›))
        · exact absurd ⟨j', rfl⟩ ‹c j' ∉ Set.range c›
      have hxsum : (∑ j, x j ^ 2) = 1 := by
        have hz : ∀ j ∈ (Finset.univ : Finset κ), j ∉ Finset.univ.image c → x j ^ 2 = 0 := by
          intro j _ hj
          have hnr : j ∉ Set.range c := by
            intro hmem
            obtain ⟨j', rfl⟩ := hmem
            exact hj (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩)
          rw [hxj j hnr]
          ring
        have h1 : ∑ j, x j ^ 2 = ∑ j' : κ', y j' ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c)) hz]
          rw [Finset.sum_image (fun a _ b _ hab => hc hab)]
          exact Finset.sum_congr rfl (fun j' _ => by rw [hxc j'])
        rw [h1, hy]
      have hinner : ∀ i' : ι', (∑ j', A (r i') (c j') * y j') = ∑ j, A (r i') j * x j := by
        intro i'
        have hz : ∀ j ∈ (Finset.univ : Finset κ), j ∉ Finset.univ.image c →
            A (r i') j * x j = 0 := by
          intro j _ hj
          have hnr : j ∉ Set.range c := by
            intro hmem
            obtain ⟨j', rfl⟩ := hmem
            exact hj (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩)
          rw [hxj j hnr, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c)) hz]
        rw [Finset.sum_image (fun a _ b _ hab => hc hab)]
        exact Finset.sum_congr rfl (fun j' _ => by rw [hxc j'])
      have hrow : ∑ i' : ι', (∑ j', A (r i') (c j') * y j') ^ 2
          ≤ ∑ i : ι, (∑ j, A i j * x j) ^ 2 := by
        have h1 : ∑ i' : ι', (∑ j', A (r i') (c j') * y j') ^ 2
            = ∑ i' : ι', (∑ j, A (r i') j * x j) ^ 2 :=
          Finset.sum_congr rfl (fun i' _ => by rw [hinner i'])
        have hstep : ∑ i' : ι', (∑ j, A (r i') j * x j) ^ 2
            = ∑ i ∈ (Finset.univ : Finset ι').image r, (∑ j, A i j * x j) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => hr hab)]
        rw [h1, hstep]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by positivity)
      calc Real.sqrt (∑ i', (∑ j', A (r i') (c j') * y j') ^ 2)
          ≤ Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) := Real.sqrt_le_sqrt hrow
        _ ≤ opNormSpectral A := le_csSup (hop_bdd A) ⟨x, hxsum, rfl⟩
    have hbdd_any : ∀ (nrows ncols : ℕ) (I : Finset (Finset (Fin nrows)))
        (J : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
        BddAbove {v : ℝ | ∃ I' ∈ I, ∃ J' ∈ J,
          v = opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nrows))
            (fun j : ↥J' => (j : Fin ncols)))} := by
      intro nrows ncols I J W
      have heq : {v : ℝ | ∃ I' ∈ I, ∃ J' ∈ J,
          v = opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nrows))
            (fun j : ↥J' => (j : Fin ncols)))} =
          Set.range (fun p : ↥I × ↥J => opNormSpectral
            (W.submatrix (fun i : ↥((p.1 : ↥I) : Finset (Fin nrows)) => (i : Fin nrows))
              (fun j : ↥((p.2 : ↥J) : Finset (Fin ncols)) => (j : Fin ncols)))) := by
        ext v
        constructor
        · rintro ⟨I', hI', J', hJ', rfl⟩
          exact ⟨⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩, rfl⟩
        · rintro ⟨⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩, rfl⟩
          exact ⟨I', hI', J', hJ', rfl⟩
      rw [heq]
      exact Set.Finite.bddAbove (Set.finite_range _)
    have hcolFam : ∀ {nrows ncols : ℕ} (I : Finset (Finset (Fin nrows)))
        (J : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
        ssnpNorm I J W ≤ ssnpNorm I {(Finset.univ : Finset (Fin ncols))} W := by
      intro nrows ncols I J W
      refine Real.sSup_le (fun v hv => ?_) (Real.sSup_nonneg (fun v hv => by
        obtain ⟨I', hI', J', hJ', rfl⟩ := hv
        exact hop_nonneg _))
      obtain ⟨I0, hI0, J0, hJ0, rfl⟩ := hv
      refine le_trans (hsub_le (W.submatrix (fun i : ↥I0 => (i : Fin nrows))
        (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols))) id
        (fun j : ↥J0 => ⟨(j : Fin ncols), Finset.mem_univ _⟩)
        (fun a b h => h) (fun a b hab => Subtype.ext (congrArg
          (fun x : ↥(Finset.univ : Finset (Fin ncols)) => (x : Fin ncols)) hab))) ?_
      exact le_csSup (hbdd_any nrows ncols I {(Finset.univ : Finset (Fin ncols))} W)
        ⟨I0, hI0, Finset.univ, Finset.mem_singleton.mpr rfl, rfl⟩
    have hrowFam : ∀ {nrows ncols : ℕ} (I : Finset (Finset (Fin nrows)))
        (J : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
        ssnpNorm I J W ≤ ssnpNorm {(Finset.univ : Finset (Fin nrows))} J W := by
      intro nrows ncols I J W
      refine Real.sSup_le (fun v hv => ?_) (Real.sSup_nonneg (fun v hv => by
        obtain ⟨I', hI', J', hJ', rfl⟩ := hv
        exact hop_nonneg _))
      obtain ⟨I0, hI0, J0, hJ0, rfl⟩ := hv
      refine le_trans (hsub_le (W.submatrix
        (fun i : ↥(Finset.univ : Finset (Fin nrows)) => (i : Fin nrows))
        (fun j : ↥J0 => (j : Fin ncols)))
        (fun i : ↥I0 => ⟨(i : Fin nrows), Finset.mem_univ _⟩) id
        (fun a b hab => Subtype.ext (congrArg
          (fun x : ↥(Finset.univ : Finset (Fin nrows)) => (x : Fin nrows)) hab))
        (fun a b h => h)) ?_
      exact le_csSup (hbdd_any nrows ncols {(Finset.univ : Finset (Fin nrows))} J W)
        ⟨Finset.univ, Finset.mem_singleton.mpr rfl, J0, hJ0, rfl⟩
    have hmono3 : s3 ≤ ssnpNorm {(Finset.univ : Finset (Fin (d + u)))}
        (admissibleIdx Nf.W2 Nf.b2) Nf.W3 :=
      hrowFam (admissibleIdx Nf.W3 Nf.b3) (admissibleIdx Nf.W2 Nf.b2) Nf.W3
    have hrhoMono : ∀ (d' D : ℕ) (N' : Net d' D) (I0 : Finset (Finset (Fin d'))),
        Net.rhoAux N' I0 ≤ Net.rhoAux N' {(Finset.univ : Finset (Fin d'))} := by
      intro d' D N'
      induction N' with
      | base d'' W b =>
          intro I0
          exact hcolFam {(Finset.univ : Finset (Fin 1))} I0 W
      | step m' W b rest ih =>
          intro I0
          exact mul_le_mul_of_nonneg_right (hcolFam (admissibleIdx W b) I0 W)
            (hrhoAuxNN m' _ rest _)
    have hTle : T ≤ Nφ.rho := hrhoMono (d + u) (m * (M + b)) Nφ (admissibleIdx Nf.W3 Nf.b3)
    calc s1 * (s2 * (s3 * T))
        ≤ s1 * (s2 * (s3 * Nφ.rho)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTle h3) h2) h1
      _ ≤ s1 * (s2 * (ssnpNorm {(Finset.univ : Finset (Fin (d + u)))}
            (admissibleIdx Nf.W2 Nf.b2) Nf.W3 * Nφ.rho)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono3 hP) h2) h1
      _ = (s1 * s2 * ssnpNorm {(Finset.univ : Finset (Fin (d + u)))}
            (admissibleIdx Nf.W2 Nf.b2) Nf.W3) * Nφ.rho := by ring
      _ ≤ 4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) * Nφ.rho := by
          have hstep := mul_le_mul_of_nonneg_right hssnp hP
          simpa only [Nat.cast_add] using hstep
      _ ≤ 4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) *
            ((6 * Real.sqrt (2 * Real.exp 1)) ^ m) :=
          mul_le_mul_of_nonneg_left (le_trans hNφrho3 hΓ3) (by positivity)
  choose Nb hNb using hbr
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    positivity
  obtain ⟨N, hNeval, hNwidth, hNrho⟩ :=
    statopia_math_node_1300468336_6aaa357c d (m * (M + b) + 3)
      ({j : Fin d // 1 ≤ α j} → Fin 2)
      (Fintype.card_pos_iff.2 ⟨fun _ => 0⟩) Nb
      (fun eps => a * (1 / (K : ℝ)) ^ (miSum α) *
        ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val)))
      (10 * (d + u)) R (fun eps => (hNb eps).2.1) (fun eps => (hNb eps).2.2) hR0
  have hcardA : Fintype.card {j : Fin d // 1 ≤ α j} ≤ d := by
    simpa using Fintype.card_subtype_le (fun j : Fin d => 1 ≤ α j)
  have hcardι : Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2)
      = 2 ^ Fintype.card {j : Fin d // 1 ≤ α j} := by
    simp
  have hcardι' : Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) ≤ 2 ^ d := by
    rw [hcardι]
    exact Nat.pow_le_pow_right (by norm_num) hcardA
  have hwidth : N.width ≤ 10 * (d + u) * 2 ^ d := by
    refine le_trans hNwidth (le_trans (Nat.mul_le_mul_right (10 * (d + u)) hcardι') ?_)
    exact le_of_eq (Nat.mul_comm (2 ^ d) (10 * (d + u)))
  have hEv : ∀ x : Fin d → ℝ, N.eval x = a * (1 / (K : ℝ)) ^ (miSum α) *
      (∑ eps : ({j : Fin d // 1 ≤ α j} → Fin 2),
        (-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (eps j).val) *
          phi (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))) := by
    intro x
    rw [hNeval, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [(hNb i).1]
    ring
  have hfeatrange : ∀ (eps : ({j : Fin d // 1 ≤ α j} → Fin 2)) (x : Fin d → ℝ)
      (j : Fin (d + u)), 0 ≤ featureVec K α τ u eps x (e.symm j) ∧
        featureVec K α τ u eps x (e.symm j) ≤ 1 := by
    intro eps x j
    obtain ⟨Nf, _, hev, hrange, _⟩ :=
      statopia_math_node_643474518_7de9136e d hd K hK α hsum1 u hαu τ hτ eps
    have h2 : Nf.eval x j = featureVec K α τ u eps x (e.symm j) := congrFun (hev x) j
    rw [← h2]
    exact hrange x j
  have hrange0 : ∀ (eps : ({j : Fin d // 1 ≤ α j} → Fin 2)) (x : Fin d → ℝ),
      x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      (fun k : Fin (d + u) => featureVec K α τ u eps x (e.symm k))
        ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 := by
    intro eps x _
    exact ⟨fun k => (hfeatrange eps x k).1, fun k => (hfeatrange eps x k).2⟩
  have hphi_err' : ∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
      |phi z - ∏ i : Fin (d + u), z i| ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
    intro z hz
    have h1 := hphierr z hz
    rw [hcast] at h1
    exact le_trans h1 (statopia_math_node_4040263833_74763853 m b M hb)
  have hphierrM : ∀ z : Fin (d + u) → ℝ, z ∈ Set.Icc (0 : Fin (d + u) → ℝ) 1 →
      |phi z - ∏ i : Fin (d + u), z i| ≤
        6 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * ((M + b : ℕ) : ℤ))) := by
    intro z hz
    have h1 := hphierr z hz
    rw [hcast] at h1
    exact h1
  have hlocal := statopia_math_node_1846549342_b302cf1f d K M u α τ a phi e N.eval hK hM
    hαu hphizero hphi_err' hrange0 hEv
  refine ⟨N, hwidth, ?_, ?_, ?_, ?_⟩
  · have hneg : ∀ m : ℕ, ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      intro m
      rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
      norm_num
    have hsq : (∑ i : ({j : Fin d // 1 ≤ α j} → Fin 2),
        (a * (1 / (K : ℝ)) ^ (miSum α) *
          ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (i j).val))) ^ 2)
        = (Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℝ) *
            (a * (1 / (K : ℝ)) ^ (miSum α)) ^ 2 := by
      calc (∑ i : ({j : Fin d // 1 ≤ α j} → Fin 2),
          (a * (1 / (K : ℝ)) ^ (miSum α) *
            ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (i j).val))) ^ 2)
          = ∑ i : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (a * (1 / (K : ℝ)) ^ (miSum α)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [mul_pow, hneg, mul_one]
        _ = (Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℝ) *
              (a * (1 / (K : ℝ)) ^ (miSum α)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hh0 : (0:ℝ) ≤ 1 / (K : ℝ) := by positivity
    have hsqrt : Real.sqrt (∑ i : ({j : Fin d // 1 ≤ α j} → Fin 2),
        (a * (1 / (K : ℝ)) ^ (miSum α) *
          ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (i j).val))) ^ 2)
        = Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) *
            (|a| * (1 / (K : ℝ)) ^ (miSum α)) := by
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hh0 _)]
    have hsqrtC : Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) *
        Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ)
        = ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) := by
      rw [← pow_two, Real.sq_sqrt (by positivity)]
    have hKr : (K : ℝ) * (1 / (K : ℝ)) ^ (miSum α) = (1 / (K : ℝ)) ^ (miSum α - 1) := by
      have hexp : (1 / (K : ℝ)) ^ (miSum α)
          = (1 / (K : ℝ)) ^ (miSum α - 1) * (1 / (K : ℝ)) := by
        rw [← pow_succ]
        congr 1
        omega
      have hK1 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by
        have hK : (K : ℝ) ≠ 0 := by positivity
        field_simp
      calc (K : ℝ) * (1 / (K : ℝ)) ^ (miSum α)
          = (K : ℝ) * ((1 / (K : ℝ)) ^ (miSum α - 1) * (1 / (K : ℝ))) := by rw [hexp]
        _ = (1 / (K : ℝ)) ^ (miSum α - 1) * ((K : ℝ) * (1 / (K : ℝ))) := by ring
        _ = (1 / (K : ℝ)) ^ (miSum α - 1) := by rw [hK1, mul_one]
    calc N.rho
        ≤ Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) * R *
            Real.sqrt (∑ i : ({j : Fin d // 1 ≤ α j} → Fin 2),
              (a * (1 / (K : ℝ)) ^ (miSum α) *
                ((-1 : ℝ) ^ (∑ j : {j : Fin d // 1 ≤ α j}, α j.1 * (i j).val))) ^ 2) := hNrho
      _ = (Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ)) *
            (4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m) *
            (|a| * (1 / (K : ℝ)) ^ (miSum α)) := by
            rw [hsqrt, hRdef]
            ring
      _ = ((Fintype.card ({j : Fin d // 1 ≤ α j} → Fin 2) : ℕ) : ℝ) *
            (4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m) *
            (|a| * (1 / (K : ℝ)) ^ (miSum α)) := by
            rw [hsqrtC]
      _ ≤ ((2 ^ d : ℕ) : ℝ) *
            (4 * Real.sqrt ((d + u : ℝ)) * (K : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m) *
            (|a| * (1 / (K : ℝ)) ^ (miSum α)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ?_
            · exact_mod_cast hcardι'
            · positivity
            · positivity
      _ = ((2 : ℝ) ^ d * 4) * Real.sqrt ((d + u : ℝ)) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ m * |a| *
            ((K : ℝ) * (1 / (K : ℝ)) ^ (miSum α)) := by
            push_cast
            ring
      _ = ((2 : ℝ) ^ d * 4) * Real.sqrt ((d + u : ℝ)) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ m * |a| *
            ((1 / (K : ℝ)) ^ (miSum α - 1)) := by rw [hKr]
      _ = (2 : ℝ) ^ (d + 2) * Real.sqrt (((d + u : ℕ) : ℝ)) *
            ((6 * Real.sqrt (2 * Real.exp 1)) ^ m) * |a| *
            ((1 / (K : ℝ)) ^ (miSum α - 1)) := by
            rw [show (2:ℝ) ^ (d + 2) = (2:ℝ)^d * 4 by rw [pow_add]; norm_num,
              Nat.cast_add]
  · exact hlocal.1
  · exact hlocal.2
  · refine ⟨phi, ?_⟩
    refine ⟨e, ?_⟩
    exact ⟨⟨hfnn, Nφ, hNφw, hNφeval, hNφrho3⟩, hphirange, hphizero, hphierrM, hEv⟩
  /- @proof-region region.target-node.session.1bc0baf8a345eb95 end -/

end Statlib.Imported

