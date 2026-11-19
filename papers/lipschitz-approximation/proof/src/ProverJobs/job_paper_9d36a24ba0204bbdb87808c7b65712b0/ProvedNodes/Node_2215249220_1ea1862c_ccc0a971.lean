import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2520867973_7d7a88b7_639faa6e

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
theorem statopia_math_node_2215249220_1ea1862c : ∀ (P a k : ℕ) (W : Matrix (Fin a) (Fin 2) ℝ) (b : Fin a → ℝ),
    let e : Fin P × Fin a ≃ Fin (P * a) := finProdFinEquiv (m := P) (n := a)
    let A : Matrix (Fin (P * a)) (Fin k) ℝ :=
      fun u j => if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) then W (e.symm u).2 (0 : Fin 2)
        else if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) + 1 then W (e.symm u).2 (1 : Fin 2) else 0
    let cc : Fin (P * a) → ℝ :=
      fun u =>
        (b (e.symm u).2 + (if 2 * ((e.symm u).1 : ℕ) < k then 0 else W (e.symm u).2 (0 : Fin 2)))
          + (if 2 * ((e.symm u).1 : ℕ) + 1 < k then 0 else W (e.symm u).2 (1 : Fin 2))
    (∀ (I : Finset (Fin (P * a))), I ∈ admissibleIdx A cc → ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin a => e (p, i) ∈ I)) ∈ admissibleIdx W b) →
      ∀ (I0 : Finset (Finset (Fin k))),
        ssnpNorm (admissibleIdx A cc) I0 A ≤
          ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W := by
  /- @proof-region region.target-node.session.851bf55af310c31a begin -/
  intro P a k W b
  dsimp only
  set e : Fin P × Fin a ≃ Fin (P * a) := finProdFinEquiv (m := P) (n := a) with he
  set A : Matrix (Fin (P * a)) (Fin k) ℝ := fun u j =>
      if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) then W (e.symm u).2 (0 : Fin 2)
      else if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) + 1 then W (e.symm u).2 (1 : Fin 2)
      else 0 with hA
  set cc : Fin (P * a) → ℝ := fun u =>
      (b (e.symm u).2 + (if 2 * ((e.symm u).1 : ℕ) < k then 0 else W (e.symm u).2 (0 : Fin 2)))
        + (if 2 * ((e.symm u).1 : ℕ) + 1 < k then 0 else W (e.symm u).2 (1 : Fin 2)) with hcc
  intro hproj I0
  set C : ℝ := ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W with hCdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    unfold ssnpNorm
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, _, J, _, rfl⟩
    unfold opNormSpectral
    exact Real.sSup_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact Real.sqrt_nonneg _)
  have hbddS : BddAbove {c : ℝ | ∃ I ∈ admissibleIdx W b,
      ∃ J ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
      c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J => (j : Fin 2)))} := by
    obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun I : ↥(admissibleIdx W b) =>
      opNormSpectral (W.submatrix (fun i : ↥(I : Finset (Fin a)) => (i : Fin a))
        (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))))
    exact ⟨M, fun c hc => by
      obtain ⟨I, hI, J, hJ, rfl⟩ := hc
      rw [Finset.mem_singleton] at hJ
      subst hJ
      exact hM ⟨⟨I, hI⟩, rfl⟩⟩
  have eig_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (D : ℝ),
      opNormSpectral B ≤ D → 0 ≤ D → ∀ y : κ → ℝ,
        ∑ i, (∑ j, B i j * y j) ^ 2 ≤ D ^ 2 * ∑ j, y j ^ 2 := by
    intro ι κ _ _ B D hB hD y
    classical
    have hbdd : BddAbove {c : ℝ | ∃ x : κ → ℝ,
        (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2)} := by
      refine ⟨Real.sqrt (∑ i, ∑ j, B i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i, (∑ j, B i j * x j) ^ 2
          ≤ ∑ i, (∑ j, B i j ^ 2) * (∑ j, x j ^ 2) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
        _ = ∑ i, ∑ j, B i j ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hx, mul_one]
    have hop : ∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        ∑ i, (∑ j, B i j * x j) ^ 2 ≤ D ^ 2 := by
      intro x hx
      have hmem : Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2) ∈
          {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
            c = Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2)} := ⟨x, hx, rfl⟩
      have hle : Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2) ≤ D :=
        le_trans (le_csSup hbdd hmem) hB
      exact (Real.sqrt_le_iff.mp hle).2
    rcases eq_or_lt_of_le (Finset.sum_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset κ)) => sq_nonneg (y j)) :
        (0 : ℝ) ≤ ∑ j, y j ^ 2) with hs | hs
    · have hb : ∑ i, (∑ j, B i j * y j) ^ 2 ≤ (∑ i, ∑ j, B i j ^ 2) * (∑ j, y j ^ 2) :=
        calc ∑ i, (∑ j, B i j * y j) ^ 2
            ≤ ∑ i, (∑ j, B i j ^ 2) * (∑ j, y j ^ 2) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
          _ = (∑ i, ∑ j, B i j ^ 2) * (∑ j, y j ^ 2) := by rw [Finset.sum_mul]
      rw [← hs, mul_zero] at hb
      rw [← hs, mul_zero]
      exact hb
    · have hne : (∑ j, y j ^ 2) ≠ 0 := ne_of_gt hs
      have hsq : Real.sqrt (∑ j, y j ^ 2) ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt (le_of_lt hs)
      have hz : ∑ j, (y j / Real.sqrt (∑ j, y j ^ 2)) ^ 2 = 1 := by
        calc ∑ j, (y j / Real.sqrt (∑ j, y j ^ 2)) ^ 2
            = ∑ j, y j ^ 2 / (∑ j, y j ^ 2) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [div_pow, hsq]
          _ = 1 := by
              rw [← Finset.sum_div]
              exact div_self hne
      have hopz := hop (fun j => y j / Real.sqrt (∑ j, y j ^ 2)) hz
      have hrel : ∀ i, (∑ j, B i j * y j) ^ 2 / (∑ j, y j ^ 2)
          = (∑ j, B i j * (y j / Real.sqrt (∑ j, y j ^ 2))) ^ 2 := by
        intro i
        have h1 : ∑ j, B i j * (y j / Real.sqrt (∑ j, y j ^ 2))
            = (∑ j, B i j * y j) / Real.sqrt (∑ j, y j ^ 2) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
        rw [h1, div_pow, hsq]
      have hA : (∑ i, (∑ j, B i j * y j) ^ 2) / (∑ j, y j ^ 2) ≤ D ^ 2 := by
        rw [Finset.sum_div]
        rw [show ∑ i, (∑ j, B i j * y j) ^ 2 / (∑ j, y j ^ 2)
            = ∑ i, (∑ j, B i j * (y j / Real.sqrt (∑ j, y j ^ 2))) ^ 2 from
              Finset.sum_congr rfl (fun i _ => hrel i)]
        exact hopz
      have h2 := mul_le_mul_of_nonneg_right hA (le_of_lt hs)
      have h3 : (∑ i, (∑ j, B i j * y j) ^ 2) / (∑ j, y j ^ 2) * (∑ j, y j ^ 2)
          = ∑ i, (∑ j, B i j * y j) ^ 2 := by
        field_simp
      rw [h3] at h2
      exact h2
  refine Real.sSup_le ?_ hC
  rintro c ⟨I, hI, J, hJ, rfl⟩
  unfold opNormSpectral
  refine Real.sSup_le ?_ hC
  rintro c ⟨x, hx, rfl⟩
  simp only [Matrix.submatrix_apply]
  refine Real.sqrt_le_iff.mpr ⟨hC, ?_⟩
  set Ip : Fin P → Finset (Fin a) := fun p => Finset.univ.filter (fun i : Fin a => e (p, i) ∈ I) with hIpdef
  have hIp : ∀ p : Fin P, Ip p ∈ admissibleIdx W b := fun p => hproj I hI p
  set ŷ : Fin k → ℝ := fun j => if h : j ∈ J then x ⟨j, h⟩ else 0 with hŷdef
  have hŷ : ∀ j : ↥J, ŷ ↑j = x j := by
    intro j
    rw [hŷdef]
    exact dif_pos j.2
  set ζ : Fin P → Fin 2 → ℝ := fun p r =>
    if h : 2 * (p : ℕ) + (r : ℕ) < k then ŷ ⟨2 * (p : ℕ) + (r : ℕ), h⟩ else 0 with hζdef
  have hfib : ∀ (F : Fin P → Fin a → ℝ),
      ∑ i : ↥I, F ((e.symm (↑i)).1) ((e.symm (↑i)).2) = ∑ p : Fin P, ∑ i : ↥(Ip p), F p i := by
    intro F
    have hmemIp : ∀ (p : Fin P) (i : Fin a), i ∈ Ip p ↔ e (p, i) ∈ I := by
      intro p i
      simp only [Ip, Finset.mem_filter, Finset.mem_univ, true_and]
    have hI : ∑ i : ↥I, F ((e.symm (↑i)).1) ((e.symm (↑i)).2)
        = ∑ u ∈ I, F ((e.symm u).1) ((e.symm u).2) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach I (fun u => F (e.symm u).1 (e.symm u).2)
    have himg : ∑ q ∈ I.image (fun u : Fin (P * a) => e.symm u), F q.1 q.2
        = ∑ u ∈ I, F ((e.symm u).1) ((e.symm u).2) :=
      Finset.sum_image (s := I) (g := fun u : Fin (P * a) => e.symm u)
        (f := fun q : Fin P × Fin a => F q.1 q.2) (fun a _ b _ hab => e.symm.injective hab)
    have hkey : ∀ v : Fin P × Fin a, e v ∈ I → v.2 ∈ Ip v.1 := by
      intro v hv
      rw [hmemIp]
      exact hv
    have hT : I.image (fun u : Fin (P * a) => e.symm u)
        = (Finset.univ : Finset (Fin P × Fin a)).filter (fun q => q.2 ∈ Ip q.1) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine hkey (e.symm u) ?_
        rwa [e.apply_symm_apply]
      · intro hq
        rw [hmemIp] at hq
        exact ⟨e q, hq, e.symm_apply_apply q⟩
    have h2 : ∑ q ∈ (Finset.univ : Finset (Fin P × Fin a)).filter (fun q => q.2 ∈ Ip q.1),
        F q.1 q.2 = ∑ p : Fin P, ∑ i : ↥(Ip p), F p i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.sum_filter]
      have hfil : (Finset.univ : Finset (Fin a)).filter (fun i => i ∈ Ip p) = Ip p := by
        ext i
        simp
      rw [hfil, ← Finset.sum_attach, Finset.univ_eq_attach]
    rw [hI, ← himg, hT, h2]
  have hrow : ∀ i : ↥I, (∑ j : ↥J, A ↑i ↑j * x j)
      = ∑ r : Fin 2, W ((e.symm (↑i)).2) r * ζ ((e.symm (↑i)).1) r := by
    intro i
    have hζapp : ∀ (p : Fin P) (r : Fin 2), ζ p r =
        if h : 2 * (p : ℕ) + (r : ℕ) < k then ŷ ⟨2 * (p : ℕ) + (r : ℕ), h⟩ else 0 := by
      intro p r
      rw [hζdef]
    have hrowA : ∑ j : ↥J, A ↑i ↑j * x j = ∑ j ∈ J, A ↑i j * ŷ j := by
      have h0 : ∑ j : ↥J, A ↑i ↑j * x j = ∑ j : ↥J, A ↑i (↑j) * ŷ (↑j) :=
        Finset.sum_congr rfl (fun j _ => by rw [hŷ j])
      rw [h0, Finset.univ_eq_attach]
      exact Finset.sum_attach J (fun u => A ↑i u * ŷ u)
    rw [hrowA]
    have hrowT : ∀ j : Fin k, A ↑i j * ŷ j
        = ∑ r : Fin 2, (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ)
            then W ((e.symm ↑i).2) r * ŷ j else 0) := by
      intro j
      rw [hA, Fin.sum_univ_two]
      have h00 : ((0 : Fin 2) : ℕ) = 0 := rfl
      have h11 : ((1 : Fin 2) : ℕ) = 1 := rfl
      rw [h00, h11, Nat.add_zero]
      by_cases h0 : (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ)
      · have h1 : ¬ ((j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + 1) := by omega
        simp [h0, h1]
      · by_cases h1 : (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + 1
        · simp [h0, h1]
        · simp [h0, h1]
    have hrowZ : ∀ r : Fin 2, ∑ j ∈ J,
        (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ) then ŷ j else 0)
          = ζ ((e.symm ↑i).1) r := by
      intro r
      by_cases hlt : 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ) < k
      · by_cases hb : (⟨2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ), hlt⟩ : Fin k) ∈ J
        · have hsum : ∑ j ∈ J,
              (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ) then ŷ j else 0)
              = ŷ ⟨2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ), hlt⟩ := by
            have hfil : J.filter (fun j : Fin k => (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ))
                = {⟨2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ), hlt⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hj⟩
                exact Fin.ext hj
              · rintro rfl
                exact ⟨hb, rfl⟩
            rw [← Finset.sum_filter, hfil]
            simp
          rw [hsum, hζapp]
          simp only [dif_pos hlt]
        · have hsum : ∑ j ∈ J,
              (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ) then ŷ j else 0) = 0 := by
            refine Finset.sum_eq_zero (fun b hbJ => ?_)
            have hne : ¬ ((b : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ)) := by
              intro hcon
              have hbeq : b = (⟨2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ), hlt⟩ : Fin k) := Fin.ext hcon
              rw [hbeq] at hbJ
              exact hb hbJ
            simp only [if_neg hne]
          rw [hsum, hζapp]
          simp only [dif_pos hlt]
          symm
          rw [hŷdef]
          simp [hb]
      · have hsum : ∑ j ∈ J,
            (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ) then ŷ j else 0) = 0 := by
          refine Finset.sum_eq_zero (fun b _ => ?_)
          have hb := b.isLt
          have hne : ¬ ((b : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ)) := by omega
          simp only [if_neg hne]
        rw [hsum, hζapp]
        simp only [dif_neg hlt]
    calc ∑ j ∈ J, A ↑i j * ŷ j
        = ∑ j ∈ J, ∑ r : Fin 2, (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ)
            then W ((e.symm ↑i).2) r * ŷ j else 0) :=
          Finset.sum_congr rfl (fun j _ => hrowT j)
      _ = ∑ r : Fin 2, ∑ j ∈ J, (if (j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ)
            then W ((e.symm ↑i).2) r * ŷ j else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin 2, W ((e.symm ↑i).2) r * ζ ((e.symm ↑i).1) r := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← hrowZ r, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hc : ((j : ℕ) = 2 * ((e.symm ↑i).1 : ℕ) + (r : ℕ))
          · simp [hc]
          · simp [hc]
  have hζsum : ∑ p : Fin P, ∑ r : Fin 2, (ζ p r) ^ 2 ≤ ∑ j : ↥J, (x j) ^ 2 := by
    have key : ∑ p : Fin P, ∑ r : Fin 2, (ζ p r) ^ 2 ≤ ∑ j : Fin k, (ŷ j) ^ 2 := by
      set W' : ℕ → ℝ := fun n => if h : n < k then ŷ ⟨n, h⟩ else 0 with hW'
      have hζW : ∀ (p : Fin P) (r : Fin 2), ζ p r = W' (2 * (p : ℕ) + (r : ℕ)) := by
        intro p r
        rw [hζdef, hW']
      have hWj : ∀ j : Fin k, W' (j : ℕ) = ŷ j := by
        intro j
        rw [hW']
        simp only [dif_pos j.isLt]
      have hinj : ∀ u v : Fin P × Fin 2,
          2 * (u.1 : ℕ) + (u.2 : ℕ) = 2 * (v.1 : ℕ) + (v.2 : ℕ) → u = v := by
        intro u v h
        have hu := u.2.isLt
        have hv := v.2.isLt
        have h1 : (u.1 : ℕ) = (v.1 : ℕ) := by omega
        have h2 : (u.2 : ℕ) = (v.2 : ℕ) := by omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hstep1 : ∑ p : Fin P, ∑ r : Fin 2, (W' (2 * (p : ℕ) + (r : ℕ))) ^ 2
          = ∑ u : Fin P × Fin 2, (W' (2 * (u.1 : ℕ) + (u.2 : ℕ))) ^ 2 :=
        (Fintype.sum_prod_type
          (f := fun u : Fin P × Fin 2 => (W' (2 * (u.1 : ℕ) + (u.2 : ℕ))) ^ 2)).symm
      have hstep2 : ∑ u : Fin P × Fin 2, (W' (2 * (u.1 : ℕ) + (u.2 : ℕ))) ^ 2
          = ∑ m ∈ (Finset.univ : Finset (Fin P × Fin 2)).image
              (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ)), (W' m) ^ 2 :=
        (Finset.sum_image (s := (Finset.univ : Finset (Fin P × Fin 2)))
          (g := fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ))
          (f := fun m : ℕ => (W' m) ^ 2)
          (fun a _ b _ hab => hinj a b hab)).symm
      have hzero : ∀ m : ℕ, k ≤ m → W' m = 0 := by
        intro m hm
        rw [hW']
        exact dif_neg (by omega)
      have hstep3 : ∑ m ∈ (Finset.univ : Finset (Fin P × Fin 2)).image
            (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ)), (W' m) ^ 2
          = ∑ m ∈ ((Finset.univ : Finset (Fin P × Fin 2)).image
              (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ))).filter
              (fun m => m < k), (W' m) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        by_cases hm : m < k
        · rw [if_pos hm]
        · have h0 : W' m = 0 := hzero m (by omega)
          rw [if_neg hm, h0]
          ring
      have hstep4 : ∑ m ∈ ((Finset.univ : Finset (Fin P × Fin 2)).image
              (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ))).filter
              (fun m => m < k), (W' m) ^ 2
          ≤ ∑ m ∈ Finset.range k, (W' m) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro m hm
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        · intro m _ _
          exact sq_nonneg _
      have hstep5 : ∑ m ∈ Finset.range k, (W' m) ^ 2 = ∑ j : Fin k, (ŷ j) ^ 2 := by
        refine (Finset.sum_bij (fun (j : Fin k) _ => (j : ℕ)) ?_ ?_ ?_ ?_).symm
        · intro j _
          exact Finset.mem_range.mpr j.isLt
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro m hm
          exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          exact congrArg (fun t => t ^ 2) (hWj j).symm
      calc ∑ p : Fin P, ∑ r : Fin 2, (ζ p r) ^ 2
          = ∑ p : Fin P, ∑ r : Fin 2, (W' (2 * (p : ℕ) + (r : ℕ))) ^ 2 :=
            Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => by rw [hζW p r]))
        _ = ∑ u : Fin P × Fin 2, (W' (2 * (u.1 : ℕ) + (u.2 : ℕ))) ^ 2 := hstep1
        _ = ∑ m ∈ (Finset.univ : Finset (Fin P × Fin 2)).image
              (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ)), (W' m) ^ 2 := hstep2
        _ = ∑ m ∈ ((Finset.univ : Finset (Fin P × Fin 2)).image
              (fun u : Fin P × Fin 2 => 2 * (u.1 : ℕ) + (u.2 : ℕ))).filter
              (fun m => m < k), (W' m) ^ 2 := hstep3
        _ ≤ ∑ m ∈ Finset.range k, (W' m) ^ 2 := hstep4
        _ = ∑ j : Fin k, (ŷ j) ^ 2 := hstep5
    have key2 : ∑ j : Fin k, (ŷ j) ^ 2 = ∑ j : ↥J, (x j) ^ 2 := by
      have hsupp : ∀ j : Fin k, j ∉ J → ŷ j = 0 := by
        intro j hj
        rw [hŷdef]
        exact dif_neg hj
      have hoff : ∑ j : Fin k, (ŷ j) ^ 2 = ∑ j ∈ J, (ŷ j) ^ 2 :=
        (Finset.sum_subset (fun j _ => Finset.mem_univ j)
          (fun j _ hj => by rw [hsupp j hj]; ring)).symm
      have hatt : ∑ j ∈ J, (ŷ j) ^ 2 = ∑ j : ↥J, (ŷ ↑j) ^ 2 := by
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach J (fun j : Fin k => (ŷ j) ^ 2)).symm
      have hx' : ∑ j : ↥J, (ŷ ↑j) ^ 2 = ∑ j : ↥J, (x j) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [hŷ j])
      rw [hoff, hatt, hx']
    rw [← key2]
    exact key
  have hstep1 : ∑ i : ↥I, (∑ j : ↥J, A ↑i ↑j * x j) ^ 2
      = ∑ p : Fin P, ∑ i : ↥(Ip p), (∑ r : Fin 2, W ↑i r * ζ p r) ^ 2 := by
    rw [show ∑ i : ↥I, (∑ j : ↥J, A ↑i ↑j * x j) ^ 2
          = ∑ i : ↥I, (∑ r : Fin 2, W ((e.symm (↑i)).2) r * ζ ((e.symm (↑i)).1) r) ^ 2 from
        Finset.sum_congr rfl (fun i _ => by rw [hrow i])]
    exact hfib (fun p i => (∑ r : Fin 2, W i r * ζ p r) ^ 2)
  have hblock : ∀ p : Fin P,
      ∑ i : ↥(Ip p), (∑ r : Fin 2, W ↑i r * ζ p r) ^ 2 ≤ C ^ 2 * ∑ r : Fin 2, (ζ p r) ^ 2 := by
    intro p
    have hb : opNormSpectral (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
        (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) ≤ C := by
      have hmem : opNormSpectral (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
          (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) ∈
          {c : ℝ | ∃ I ∈ admissibleIdx W b,
            ∃ J ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
            c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J => (j : Fin 2)))} :=
        ⟨Ip p, hIp p, Finset.univ, by simp, rfl⟩
      exact le_csSup hbddS hmem
    have h := eig_bound (ι := ↥(Ip p)) (κ := ↥(Finset.univ : Finset (Fin 2)))
        (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
          (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) C hb hC
        (fun j : ↥(Finset.univ : Finset (Fin 2)) => ζ p (j : Fin 2))
    simp only [Matrix.submatrix_apply, Finset.univ_eq_attach] at h ⊢
    exact h
  have hζone : ∑ p : Fin P, ∑ r : Fin 2, (ζ p r) ^ 2 ≤ 1 := by
    rw [← hx]
    exact hζsum
  calc ∑ i : ↥I, (∑ j : ↥J, A ↑i ↑j * x j) ^ 2
      = ∑ p : Fin P, ∑ i : ↥(Ip p), (∑ r : Fin 2, W ↑i r * ζ p r) ^ 2 := hstep1
    _ ≤ ∑ p : Fin P, C ^ 2 * ∑ r : Fin 2, (ζ p r) ^ 2 := Finset.sum_le_sum (fun p _ => hblock p)
    _ = C ^ 2 * ∑ p : Fin P, ∑ r : Fin 2, (ζ p r) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left hζone
        exact sq_nonneg C
    _ = C ^ 2 := by rw [mul_one]
  /- @proof-region region.target-node.session.851bf55af310c31a end -/

end Statlib.Imported

