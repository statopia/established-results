import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_981800461_016ac316_c05f5fa5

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
theorem statopia_math_node_3561409415_1d7af80b : ∀ (K Pc cp : ℕ) (hK : 1 ≤ K) (hcp : cp ≤ 1)
    (m : ℕ → ℕ) (hm_lo : ∀ k, k ≤ K → 1 ≤ m k) (hm_hi : ∀ k, k ≤ K → m k ≤ 20)
    (V : (k : ℕ) → Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (bv : (k : ℕ) → Fin (m (k + 1)) → ℝ)
    (D : ℕ) (Jtop : Finset (Finset (Fin (m 0))))
    (rest : Net (Pc * m K + cp) D),
    let Jcol : (k : ℕ) → Finset (Finset (Fin (m k))) :=
      Nat.rec (motive := fun k => Finset (Finset (Fin (m k)))) Jtop
        (fun k _ => admissibleIdx (V k) (bv k))
    let gstack : (Fin (m 0) → ℝ) → (Fin (m K) → ℝ) :=
      Nat.rec (motive := fun k => (Fin (m 0) → ℝ) → (Fin (m k) → ℝ))
        (fun y => y)
        (fun k ih y i => max ((∑ ip : Fin (m k), V k i ip * ih y ip) + bv k i) 0) K
    (∃ T : Net (Pc * m 0 + cp) (D + K), ∃ I1 : Finset (Finset (Fin (Pc * m K + cp))),
      (∀ (y : Fin (Pc * m 0 + cp) → ℝ), (hy : ∀ q, 0 ≤ y q) →
          ∃ L : Fin (Pc * m K + cp) → ℝ,
            (T.eval y = rest.eval L) ∧
            (∀ (p : Fin Pc) (i : Fin (m K)),
              L ⟨(p : ℕ) * m K + (i : ℕ), by
                  have hle : ((p : ℕ) + 1) * m K ≤ Pc * m K :=
                    Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl (m K))
                  have heq : ((p : ℕ) + 1) * m K = (p : ℕ) * m K + m K :=
                    Nat.succ_mul _ _
                  have hi : (i : ℕ) < m K := i.isLt
                  omega⟩
                = gstack (fun s : Fin (m 0) =>
                    y ⟨(p : ℕ) * m 0 + (s : ℕ), by
                      have hle : ((p : ℕ) + 1) * m 0 ≤ Pc * m 0 :=
                        Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl (m 0))
                      have heq : ((p : ℕ) + 1) * m 0 = (p : ℕ) * m 0 + m 0 :=
                        Nat.succ_mul _ _
                      have hs : (s : ℕ) < m 0 := s.isLt
                      omega⟩) i) ∧
            (∀ (hcp1 : cp = 1),
              L ⟨Pc * m K, by omega⟩ = y ⟨Pc * m 0, by omega⟩)) ∧
      (T.width ≤ max (Pc * m 0 + cp) (max rest.width (Pc * 20 + cp))) ∧
      (∀ (I0 : Finset (Finset (Fin (Pc * m 0 + cp)))),
          (∀ J ∈ I0, ∀ p : Fin Pc,
            ((Finset.univ : Finset (Fin (m 0))).filter
              (fun s : Fin (m 0) =>
                (⟨(p : ℕ) * m 0 + (s : ℕ), by
                  have hle : ((p : ℕ) + 1) * m 0 ≤ Pc * m 0 :=
                    Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl (m 0))
                  have heq : ((p : ℕ) + 1) * m 0 = (p : ℕ) * m 0 + m 0 :=
                    Nat.succ_mul _ _
                  have hs : (s : ℕ) < m 0 := s.isLt
                  omega⟩ : Fin (Pc * m 0 + cp)) ∈ J)) ∈ Jtop) →
          T.rhoAux I0 ≤
            (∏ k : Fin K,
              max 1 (ssnpNorm (admissibleIdx (V (k : ℕ)) (bv (k : ℕ)))
                (Jcol (k : ℕ)) (V (k : ℕ)))) * rest.rhoAux I1)) := by
  /- @proof-region region.target-node.session.c6876c3d13b46201 begin -/
  intro K
  induction K with
  | zero =>
    intro Pc cp hK
    exact absurd hK (by omega)
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · subst h0
      intro Pc cp hK hcp m hm_lo hm_hi V bv D Jtop rest
      dsimp only
      have hdep := statopia_math_node_981800461_016ac316 (m 0) (m 1) Pc cp (Pc * m 0 + cp)
        (V 0) (bv 0) 1 (by norm_num) (hm_lo 1 (by omega)) hcp
        (by rw [Nat.mul_comm (m 0) Pc])
      obtain ⟨L0, bL0, hrest⟩ := hdep
      obtain ⟨hblk, hpt, hunused, hadm, hssnp⟩ := hrest
      let Jcol : (k : ℕ) → Finset (Finset (Fin (m k))) :=
        Nat.rec (motive := fun k => Finset (Finset (Fin (m k)))) Jtop
          (fun k _ => admissibleIdx (V k) (bv k))
      have hb1 : ∀ (p : Fin Pc) (s : Fin (m 1)),
          (p : ℕ) * m 1 + (s : ℕ) < Pc * m 1 + cp := by
        intro p s
        have h2 : ((p : ℕ) + 1) * m 1 ≤ Pc * m 1 :=
          Nat.mul_le_mul_right (m 1) (Nat.succ_le_of_lt p.isLt)
        have h3 : ((p : ℕ) + 1) * m 1 = (p : ℕ) * m 1 + m 1 :=
          Nat.succ_mul (p : ℕ) (m 1)
        omega
      have hb0 : ∀ (p : Fin Pc) (s : Fin (m 0)),
          (p : ℕ) * m 0 + (s : ℕ) < Pc * m 0 + cp := by
        intro p s
        have h2 : ((p : ℕ) + 1) * m 0 ≤ Pc * m 0 :=
          Nat.mul_le_mul_right (m 0) (Nat.succ_le_of_lt p.isLt)
        have h3 : ((p : ℕ) + 1) * m 0 = (p : ℕ) * m 0 + m 0 :=
          Nat.succ_mul (p : ℕ) (m 0)
        omega
      have hmax0 : ∀ a : ℝ, 0 ≤ a → max a 0 = a :=
        fun a ha => le_antisymm (max_le le_rfl ha) (le_max_left a 0)
      have hρnn : ∀ {d D : ℕ} (N : Net d D) (I : Finset (Finset (Fin d))), 0 ≤ N.rhoAux I := by
        intro d D N
        induction N with
        | base dd W b => intro I; exact Real.sSup_nonneg (by
            rintro c ⟨I', _, J', _, hc⟩
            rw [hc]
            exact Real.sSup_nonneg (by
              rintro c' ⟨x, _, rfl⟩
              exact Real.sqrt_nonneg _))
        | step mm W b rest ihh =>
          intro I
          exact mul_nonneg (Real.sSup_nonneg (by
              rintro c ⟨I', _, J', _, hc⟩
              rw [hc]
              exact Real.sSup_nonneg (by
                rintro c' ⟨x, _, rfl⟩
                exact Real.sqrt_nonneg _))) (ihh _)
      let T : Net (Pc * m 0 + cp) (D + 1) := Net.step (Pc * m 1 + cp) L0 bL0 rest
      refine ⟨T, admissibleIdx L0 bL0, ?_, ?_, ?_⟩
      · intro y hy
        let y' : Fin (Pc * m 1 + cp) → ℝ :=
          fun k => max ((∑ j : Fin (Pc * m 0 + cp), L0 k j * y j) + bL0 k) 0
        refine ⟨y', ?_, ?_, ?_⟩
        · rfl
        · intro p i
          show max ((∑ j : Fin (Pc * m 0 + cp), L0 ⟨(p : ℕ) * m 1 + (i : ℕ), hb1 p i⟩ j * y j)
              + bL0 ⟨(p : ℕ) * m 1 + (i : ℕ), hb1 p i⟩) 0
            = max ((∑ ip : Fin (m 0), V 0 i ip * y ⟨(p : ℕ) * m 0 + (ip : ℕ), hb0 p ip⟩)
              + bv 0 i) 0
          rw [hblk y p i, one_mul]
        · intro hcp1
          show max ((∑ j : Fin (Pc * m 0 + cp), L0 ⟨Pc * m 1, by omega⟩ j * y j)
              + bL0 ⟨Pc * m 1, by omega⟩) 0 = y ⟨Pc * m 0, by omega⟩
          rw [hpt (by omega) y, hmax0 _ (hy _)]
          exact congrArg y (Fin.ext (Nat.mul_comm (m 0) Pc))
      · show max (Pc * m 0 + cp) rest.width ≤ max (Pc * m 0 + cp) (max rest.width (Pc * 20 + cp))
        exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · intro I0 hproj
        have hf0 : ssnpNorm (admissibleIdx L0 bL0) I0 L0 ≤
            max 1 (ssnpNorm (admissibleIdx (V 0) (bv 0)) Jtop (V 0)) := by
          have h := hssnp I0 Jtop (fun J hJ p => hproj J hJ p)
          simpa using h
        have hnn : (0 : ℝ) ≤ rest.rhoAux (admissibleIdx L0 bL0) := hρnn rest _
        have hstep : ssnpNorm (admissibleIdx L0 bL0) I0 L0 * rest.rhoAux (admissibleIdx L0 bL0)
            ≤ max 1 (ssnpNorm (admissibleIdx (V 0) (bv 0)) Jtop (V 0))
              * rest.rhoAux (admissibleIdx L0 bL0) :=
          mul_le_mul_of_nonneg_right hf0 hnn
        have hprod0 : (∏ k : Fin (0 + 1),
              max 1 (ssnpNorm (admissibleIdx (V (k : ℕ)) (bv (k : ℕ))) (Jcol (k : ℕ)) (V (k : ℕ))))
            = max 1 (ssnpNorm (admissibleIdx (V 0) (bv 0)) Jtop (V 0)) := by
          rw [Fin.prod_univ_succ]
          simp
          rfl
        show T.rhoAux I0 ≤ (∏ k : Fin (0 + 1),
              max 1 (ssnpNorm (admissibleIdx (V (k : ℕ)) (bv (k : ℕ))) (Jcol (k : ℕ)) (V (k : ℕ))))
          * rest.rhoAux (admissibleIdx L0 bL0)
        exact le_trans hstep (le_of_eq (by rw [hprod0]))
    · intro Pc cp hK hcp m hm_lo hm_hi V bv D Jtop rest
      dsimp only
      have hIH := ih Pc cp hpos hcp (fun k => m (k + 1))
        (fun k hk => hm_lo (k + 1) (by omega))
        (fun k hk => hm_hi (k + 1) (by omega))
        (fun k => V (k + 1)) (fun k => bv (k + 1)) D (admissibleIdx (V 0) (bv 0)) rest
      dsimp only at hIH
      obtain ⟨T', I1, hT'eval, hT'width, hT'rho⟩ := hIH
      have hdep := statopia_math_node_981800461_016ac316 (m 0) (m 1) Pc cp (Pc * m 0 + cp)
        (V 0) (bv 0) 1 (by norm_num) (hm_lo 1 (by omega)) hcp
        (by rw [Nat.mul_comm (m 0) Pc])
      obtain ⟨L0, bL0, hrest⟩ := hdep
      obtain ⟨hblk, hpt, hunused, hadm, hssnp⟩ := hrest
      let Jcol : (k : ℕ) → Finset (Finset (Fin (m k))) :=
        Nat.rec (motive := fun k => Finset (Finset (Fin (m k)))) Jtop
          (fun k _ => admissibleIdx (V k) (bv k))
      let gstack : (k : ℕ) → (Fin (m 0) → ℝ) → (Fin (m k) → ℝ) :=
        Nat.rec (motive := fun k => (Fin (m 0) → ℝ) → (Fin (m k) → ℝ)) (fun y => y)
          (fun k ih y i => max ((∑ ip : Fin (m k), V k i ip * ih y ip) + bv k i) 0)
      let Jcol' : (k : ℕ) → Finset (Finset (Fin (m (k + 1)))) :=
        Nat.rec (motive := fun k => Finset (Finset (Fin (m (k + 1)))))
          (admissibleIdx (V 0) (bv 0)) (fun k _ => admissibleIdx (V (k + 1)) (bv (k + 1)))
      let gstack' : (k : ℕ) → (Fin (m 1) → ℝ) → (Fin (m (k + 1)) → ℝ) :=
        Nat.rec (motive := fun k => (Fin (m 1) → ℝ) → (Fin (m (k + 1)) → ℝ)) (fun y => y)
          (fun k ih y i =>
            max ((∑ ip : Fin (m (k + 1)), V (k + 1) i ip * ih y ip) + bv (k + 1) i) 0)
      let f : Fin (K + 1) → ℝ := fun k =>
        max 1 (ssnpNorm (admissibleIdx (V (k : ℕ)) (bv (k : ℕ))) (Jcol (k : ℕ)) (V (k : ℕ)))
      have hgs : ∀ (k : ℕ) (z : Fin (m 0) → ℝ), gstack' k (gstack 1 z) = gstack (k + 1) z := by
        intro k
        induction k with
        | zero => intro z; rfl
        | succ k ihk =>
          intro z
          funext i
          exact congrArg
            (fun w => max ((∑ ip : Fin (m (k + 1)), V (k + 1) i ip * w ip) + bv (k + 1) i) 0)
            (ihk z)
      have hJcol'_eq : ∀ k : ℕ, Jcol' k = Jcol (k + 1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k _ => rfl
      have hopnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
          0 ≤ opNormSpectral A := by
        intro ι κ _ _ A
        refine Real.sSup_nonneg ?_
        rintro c ⟨x, _, rfl⟩
        exact Real.sqrt_nonneg _
      have hssnpnn : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
          (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
          0 ≤ ssnpNorm Irows Jcols W := by
        intro ncols nrows Irows Jcols W
        refine Real.sSup_nonneg ?_
        rintro c ⟨I, _, J, _, rfl⟩
        exact hopnn _
      have hρnn : ∀ {d D : ℕ} (N : Net d D) (I : Finset (Finset (Fin d))), 0 ≤ N.rhoAux I := by
        intro d D N
        induction N with
        | base dd W b => intro I; exact hssnpnn _ _ _
        | step mm W b rest ihh =>
          intro I
          exact mul_nonneg (hssnpnn _ _ _) (ihh _)
      have hb1 : ∀ (p : Fin Pc) (s : Fin (m 1)),
          (p : ℕ) * m 1 + (s : ℕ) < Pc * m 1 + cp := by
        intro p s
        have h2 : ((p : ℕ) + 1) * m 1 ≤ Pc * m 1 :=
          Nat.mul_le_mul_right (m 1) (Nat.succ_le_of_lt p.isLt)
        have h3 : ((p : ℕ) + 1) * m 1 = (p : ℕ) * m 1 + m 1 :=
          Nat.succ_mul (p : ℕ) (m 1)
        omega
      have hb0 : ∀ (p : Fin Pc) (s : Fin (m 0)),
          (p : ℕ) * m 0 + (s : ℕ) < Pc * m 0 + cp := by
        intro p s
        have h2 : ((p : ℕ) + 1) * m 0 ≤ Pc * m 0 :=
          Nat.mul_le_mul_right (m 0) (Nat.succ_le_of_lt p.isLt)
        have h3 : ((p : ℕ) + 1) * m 0 = (p : ℕ) * m 0 + m 0 :=
          Nat.succ_mul (p : ℕ) (m 0)
        omega
      have hmax0 : ∀ a : ℝ, 0 ≤ a → max a 0 = a :=
        fun a ha => le_antisymm (max_le le_rfl ha) (le_max_left a 0)
      let T : Net (Pc * m 0 + cp) (D + (K + 1)) := Net.step (Pc * m 1 + cp) L0 bL0 T'
      refine ⟨T, I1, ?_, ?_, ?_⟩
      · intro y hy
        let y' : Fin (Pc * m 1 + cp) → ℝ :=
          fun k => max ((∑ j : Fin (Pc * m 0 + cp), L0 k j * y j) + bL0 k) 0
        obtain ⟨L, hL1, hL2, hL3⟩ := hT'eval y' (fun q => le_max_right _ _)
        refine ⟨L, hL1, ?_, ?_⟩
        · intro p i
          refine Eq.trans (hL2 p i) ?_
          have h1 : (fun s : Fin (m 1) => y' ⟨(p : ℕ) * m 1 + (s : ℕ), hb1 p s⟩)
              = gstack 1 (fun s : Fin (m 0) => y ⟨(p : ℕ) * m 0 + (s : ℕ), hb0 p s⟩) := by
            funext s
            show max ((∑ j : Fin (Pc * m 0 + cp),
                  L0 ⟨(p : ℕ) * m 1 + (s : ℕ), hb1 p s⟩ j * y j)
                + bL0 ⟨(p : ℕ) * m 1 + (s : ℕ), hb1 p s⟩) 0
              = max ((∑ ip : Fin (m 0),
                  V 0 s ip * y ⟨(p : ℕ) * m 0 + (ip : ℕ), hb0 p ip⟩) + bv 0 s) 0
            rw [hblk y p s, one_mul]
          exact Eq.trans (congrArg (fun w => gstack' K w i) h1)
            (congrFun (hgs K (fun s : Fin (m 0) => y ⟨(p : ℕ) * m 0 + (s : ℕ), hb0 p s⟩)) i)
        · intro hcp1
          refine Eq.trans (hL3 hcp1) ?_
          show max ((∑ j : Fin (Pc * m 0 + cp), L0 ⟨Pc * m 1, by omega⟩ j * y j)
              + bL0 ⟨Pc * m 1, by omega⟩) 0 = y ⟨Pc * m 0, by omega⟩
          rw [hpt (by omega) y, hmax0 _ (hy _)]
          exact congrArg y (Fin.ext (Nat.mul_comm (m 0) Pc))
      · have hB : Pc * m 1 + cp ≤ Pc * 20 + cp := by
          have h := hm_hi 1 (by omega)
          have h2 : Pc * m 1 ≤ Pc * 20 := Nat.mul_le_mul_left Pc h
          omega
        have hW' : T'.width ≤ max rest.width (Pc * 20 + cp) :=
          le_trans hT'width (max_le (le_trans hB (le_max_right _ _)) (le_refl _))
        show max (Pc * m 0 + cp) T'.width
          ≤ max (Pc * m 0 + cp) (max rest.width (Pc * 20 + cp))
        exact max_le (le_max_left _ _) (le_trans hW' (le_max_right _ _))
      · intro I0 hproj
        have hf0 : ssnpNorm (admissibleIdx L0 bL0) I0 L0 ≤
            max 1 (ssnpNorm (admissibleIdx (V 0) (bv 0)) Jtop (V 0)) := by
          have h := hssnp I0 Jtop (fun J hJ p => hproj J hJ p)
          simpa using h
        have hb : T'.rhoAux (admissibleIdx L0 bL0) ≤
            (∏ k : Fin K, f k.succ) * rest.rhoAux I1 := by
          refine le_trans (hT'rho (admissibleIdx L0 bL0) (fun J hJ p => hadm J hJ p)) ?_
          apply mul_le_mul_of_nonneg_right
          · apply Finset.prod_le_prod
            · intro k _
              exact le_trans zero_le_one (le_max_left _ _)
            · intro k _
              apply le_of_eq
              exact congrArg
                (fun w => max 1 (ssnpNorm (admissibleIdx (V ((k : ℕ) + 1)) (bv ((k : ℕ) + 1)))
                  w (V ((k : ℕ) + 1)))) (hJcol'_eq (k : ℕ))
          · exact hρnn rest I1
        have hf0nn : (0 : ℝ) ≤ f 0 := le_trans zero_le_one (le_max_left _ _)
        have hTrho : T.rhoAux I0 =
            ssnpNorm (admissibleIdx L0 bL0) I0 L0 * T'.rhoAux (admissibleIdx L0 bL0) := rfl
        show T.rhoAux I0 ≤ (∏ k : Fin (K + 1), f k) * rest.rhoAux I1
        rw [hTrho]
        refine (mul_le_mul hf0 hb (hρnn T' _) hf0nn).trans (le_of_eq ?_)
        have hf0eq : f 0 = max 1 (ssnpNorm (admissibleIdx (V 0) (bv 0)) Jtop (V 0)) := rfl
        rw [Fin.prod_univ_succ, hf0eq]
        ring
  /- @proof-region region.target-node.session.c6876c3d13b46201 end -/

end Statlib.Imported

