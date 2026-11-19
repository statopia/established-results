import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1303994617_dd4a6899_1e1488ab
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_2258710172_db7e6de4_613fbe1d
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_2463605949_f0e1bfb6_6bc96036
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4225584971_5efcaa95_3d71178d

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2239941350_0af6fb80 : ∀ (d L m : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (Wstar : ℕ) (hW : 1 ≤ Wstar) (G : ℝ) (hG : 1 ≤ G)
    (Ns : Fin m → LNN.FNNRep d L)
    (hwidth : ∀ j : Fin m, (Ns j).width ≤ Wstar)
    (hrho : ∀ j : Fin m, (Ns j).rho ≤ G),
    ∃ N : LNN.FNNRep d L,
      N.toFun = (fun x : Fin d → ℝ => ∑ j : Fin m, (Ns j).toFun x) ∧
      N.width ≤ m * Wstar + d + 1 ∧
      N.rho ≤ (m : ℝ) * G := by
  /- @proof-region region.target-node.session.85145b1ae68e883e begin -/
  intro d L m hd hL hm Wstar hW G hG Ns hwidth hrho
  classical
  have hfamneG : ∀ (M : LNN.FNNRep d L) (k : ℕ), (M.vertexFam k).Nonempty := by
    intro M k
    rcases eq_or_ne k (L + 1) with h | h
    · refine ⟨Finset.univ, ?_⟩
      rw [show M.vertexFam k = {Finset.univ} from by
        simp only [LNN.FNNRep.vertexFam, h, if_pos]]
      exact Finset.mem_singleton_self _
    · rw [show M.vertexFam k = (if k = L + 1 then {Finset.univ} else M.vertexFamAux k)
          from rfl, if_neg h]
      rcases k with _ | kk
      · exact ⟨Finset.univ, Finset.mem_singleton_self _⟩
      · refine ⟨∅, ?_⟩
        simp [LNN.FNNRep.vertexFamAux, idxFamily]
  have hbddG : ∀ (M : LNN.FNNRep d L) (k : ℕ),
      BddAbove {r : ℝ | ∃ I ∈ M.vertexFam (k + 1), ∃ J ∈ M.vertexFam k,
        r = subOpNorm (M.W k) I J} := by
    intro M k
    refine ⟨(M.vertexFam (k + 1)).sup' (hfamneG M (k + 1))
      (fun I => (M.vertexFam k).sup' (hfamneG M k) (fun J => subOpNorm (M.W k) I J)), ?_⟩
    rintro r ⟨I, hI, J, hJ, rfl⟩
    exact le_trans (Finset.le_sup' (fun J => subOpNorm (M.W k) I J) hJ)
      (Finset.le_sup' (fun I => (M.vertexFam k).sup' (hfamneG M k)
        (fun J => subOpNorm (M.W k) I J)) hI)
  have hle_sup : ∀ (M : LNN.FNNRep d L) (k : ℕ) (I : Finset (Fin (M.p (k + 1))))
      (J : Finset (Fin (M.p k))), I ∈ M.vertexFam (k + 1) → J ∈ M.vertexFam k →
      subOpNorm (M.W k) I J ≤ M.ssnpLayer k := by
    intro M k I J hI hJ
    exact le_csSup (hbddG M k) ⟨I, hI, J, hJ, rfl⟩
  have hbal : ∀ j : Fin m, ∃ N' : LNN.FNNRep d L,
      N'.toFun = (Ns j).toFun ∧ N'.width ≤ Wstar ∧
      ∀ l : ℕ, l ≤ L → N'.ssnpLayer l ≤ G ^ (1 / ((L : ℝ) + 1)) := by
    intro j
    obtain ⟨N', h1, h2, h3⟩ :=
      statopia_math_node_2463605949_f0e1bfb6 d L hL (Ns j) G hG (hrho j)
    exact ⟨N', h1, le_trans h2 (hwidth j), h3⟩
  choose N' htoFun hwidth' hlayer using hbal
  have hGbig : (0 : ℝ) ≤ G := by linarith
  have hBnonneg : (0 : ℝ) ≤ G ^ (1 / ((L : ℝ) + 1)) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < G) _)
  have hpowbig : (G ^ (1 / ((L : ℝ) + 1))) ^ (L + 1) = G := by
    have hcast : (1 / ((L : ℝ) + 1)) * ((L + 1 : ℕ) : ℝ) = 1 := by
      have hL' : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hL', one_div, inv_mul_cancel₀]
      positivity
    rw [← Real.rpow_mul_natCast hGbig (1 / ((L : ℝ) + 1)) (L + 1), hcast, Real.rpow_one]

  have hcomb : ∃ N : LNN.FNNRep d L,
      N.toFun = (fun x : Fin d → ℝ => ∑ j : Fin m, (N' j).toFun x) ∧
      N.width ≤ m * Wstar + d + 1 ∧
      N.rho ≤ (m : ℝ) * G := by
    set pN : ℕ → ℕ := fun l => if l = 0 then d else if l = L + 1 then 1
      else ∑ j : Fin m, (N' j).p l with hpN
    have hpN_zero : pN 0 = d := by
      simp [hpN]
    have hpN_last : pN (L + 1) = 1 := by
      simp [hpN]
    have hpN_pos : ∀ l, l ≤ L + 1 → 1 ≤ pN l := by
      intro l hl
      simp only [hpN]
      by_cases h0 : l = 0
      · rw [if_pos h0]
        exact hd
      · rw [if_neg h0]
        by_cases h1 : l = L + 1
        · rw [if_pos h1]
        · rw [if_neg h1]
          have hb : ∀ j : Fin m, 1 ≤ (N' j).p l := fun j => (N' j).hp_pos l hl
          have h2 : (∑ j : Fin m, (1 : ℕ)) ≤ ∑ j : Fin m, (N' j).p l :=
            Finset.sum_le_sum fun j _ => hb j
          have h3 : (∑ j : Fin m, (1 : ℕ)) = m := by simp
          omega
    have hpN_width : ∀ l, l ≤ L + 1 → pN l ≤ m * Wstar + d + 1 := by
      intro l hl
      have hmW : 1 ≤ m * Wstar := by
        have h := Nat.mul_le_mul hm hW
        simpa using h
      simp only [hpN]
      by_cases h0 : l = 0
      · rw [if_pos h0]
        omega
      · rw [if_neg h0]
        by_cases h1 : l = L + 1
        · rw [if_pos h1]
          omega
        · rw [if_neg h1]
          have hb : ∀ j : Fin m, (N' j).p l ≤ Wstar := by
            intro j
            have hmem : l ∈ Finset.range (L + 2) := Finset.mem_range.mpr (by omega)
            exact le_trans (Finset.le_sup (f := (N' j).p) hmem) (hwidth' j)
          have hsum : (∑ j : Fin m, (N' j).p l) ≤ ∑ j : Fin m, Wstar :=
            Finset.sum_le_sum fun j _ => hb j
          have hcard : (∑ j : Fin m, Wstar) = m * Wstar := by simp
          omega
    have hpN_mid : ∀ l : ℕ, 1 ≤ l → l ≤ L → pN l = ∑ j : Fin m, (N' j).p l := by
      intro l h1 h2
      simp only [hpN]
      rw [if_neg (by omega), if_neg (by omega)]
    have hcard : ∀ (l : ℕ), 1 ≤ l → l ≤ L →
        Fintype.card (Σ j : Fin m, Fin ((N' j).p l)) = pN l := by
      intro l h1 h2
      rw [Fintype.card_sigma, hpN_mid l h1 h2]
      simp
    have he : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ L),
        (Σ j : Fin m, Fin ((N' j).p l)) ≃ Fin (pN l) :=
      fun l h1 h2 => Fintype.equivFinOfCardEq (hcard l h1 h2)
    have he1 : (Σ j : Fin m, Fin ((N' j).p 1)) ≃ Fin (pN 1) := he 1 le_rfl hL
    have hssnn : ∀ (M : LNN.FNNRep d L) (k : ℕ), 0 ≤ M.ssnpLayer k := by
      intro M k
      show 0 ≤ sSup {r : ℝ | ∃ I ∈ M.vertexFam (k + 1), ∃ J ∈ M.vertexFam k,
        r = subOpNorm (M.W k) I J}
      refine Real.sSup_nonneg ?_
      rintro r ⟨I, -, J, -, rfl⟩
      exact norm_nonneg _

    have hwidth_abs : ∀ (M : LNN.FNNRep d L),
        (∀ l : ℕ, l ≤ L + 1 → M.p l ≤ m * Wstar + d + 1) → M.width ≤ m * Wstar + d + 1 := by
      intro M hM
      show (Finset.range (L + 2)).sup M.p ≤ m * Wstar + d + 1
      refine Finset.sup_le fun l hl => hM l ?_
      have hr := Finset.mem_range.mp hl
      omega
    have hpN_width_abs : ∀ (M : LNN.FNNRep d L), M.p = pN → M.width ≤ m * Wstar + d + 1 := by
      intro M hM
      refine hwidth_abs M ?_
      intro l hl
      rw [hM]
      exact hpN_width l hl
    have hfirstW : ∀ (e : (Σ j : Fin m, Fin ((N' j).p 1)) ≃ Fin (pN 1)),
        e = he 1 le_rfl hL →
        ∃ Wm : Matrix (Fin (pN 1)) (Fin d) ℝ,
          ∀ (j : Fin m) (i : Fin ((N' j).p 1)) (q : Fin d),
            Wm (e ⟨j, i⟩) q = (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q) := by
      intro e _
      refine ⟨fun a q => (N' (e.symm a).1).W 0 ((e.symm a).2)
        (Fin.cast ((N' (e.symm a).1).hp_zero.symm) q), ?_⟩
      intro j i q
      exact congrArg (fun x : (Σ j : Fin m, Fin ((N' j).p 1)) =>
        (N' x.1).W 0 x.2 (Fin.cast ((N' x.1).hp_zero.symm) q))
        (Equiv.symm_apply_apply e ⟨j, i⟩)
    have hfirstb : ∀ (e : (Σ j : Fin m, Fin ((N' j).p 1)) ≃ Fin (pN 1)),
        e = he 1 le_rfl hL →
        ∃ bm : Fin (pN 1) → ℝ,
          ∀ (st : Σ j : Fin m, Fin ((N' j).p 1)),
            bm (e st) = (N' st.1).b 0 st.2 := by
      intro e _
      refine ⟨fun a => (N' (e.symm a).1).b 0 (e.symm a).2, ?_⟩
      intro st
      exact congrArg (fun x : (Σ j : Fin m, Fin ((N' j).p 1)) => (N' x.1).b 0 x.2)
        (Equiv.symm_apply_apply e st)
    have hlastW : ∀ (e : (Σ j : Fin m, Fin ((N' j).p L)) ≃ Fin (pN L)),
        e = he L hL le_rfl →
        ∃ Wm : Matrix (Fin (pN (L + 1))) (Fin (pN L)) ℝ,
          ∀ (j : Fin m) (q : Fin ((N' j).p L)),
            Wm ⟨0, by rw [hpN_last]; decide⟩ (e ⟨j, q⟩)
              = (N' j).W L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) q := by
      intro e _
      refine ⟨fun _ b => (N' (e.symm b).1).W L
        (Fin.cast ((N' (e.symm b).1).hp_last.symm) ⟨0, by decide⟩) (e.symm b).2, ?_⟩
      intro j q
      exact congrArg (fun x : (Σ j : Fin m, Fin ((N' j).p L)) =>
        (N' x.1).W L (Fin.cast ((N' x.1).hp_last.symm) ⟨0, by decide⟩) x.2)
        (Equiv.symm_apply_apply e ⟨j, q⟩)
    have hlastb : ∃ bm : Fin (pN (L + 1)) → ℝ,
        ∀ (i : Fin (pN (L + 1))), bm i
          = ∑ j : Fin m, (N' j).b L (Fin.cast ((N' j).hp_last.symm) (Fin.cast hpN_last i)) := by
      refine ⟨fun i => ∑ j : Fin m,
        (N' j).b L (Fin.cast ((N' j).hp_last.symm) (Fin.cast hpN_last i)), ?_⟩
      intro i
      rfl
    have hblockMul : ∀ (m' n' : Fin m → ℕ)
        (A : (j : Fin m) → Matrix (Fin (m' j)) (Fin (n' j)) ℝ)
        (x : (Σ j : Fin m, Fin (n' j)) → ℝ)
        (j : Fin m) (i : Fin (m' j)),
        (Matrix.blockDiagonal' A).mulVec x ⟨j, i⟩
          = (A j).mulVec (fun q => x ⟨j, q⟩) i := by
      intro m' n' A x j i
      have hL : (Matrix.blockDiagonal' A).mulVec x ⟨j, i⟩
          = ∑ a : Fin m, ∑ b : Fin (n' a),
              Matrix.blockDiagonal' A ⟨j, i⟩ ⟨a, b⟩ * x ⟨a, b⟩ := by
        show (∑ y : (Σ a : Fin m, Fin (n' a)),
          Matrix.blockDiagonal' A ⟨j, i⟩ y * x y) = _
        rw [← Finset.univ_sigma_univ, Finset.sum_sigma']
      have hR : (A j).mulVec (fun q => x ⟨j, q⟩) i
          = ∑ b : Fin (n' j), A j i b * x ⟨j, b⟩ := by
        show (∑ q : Fin (n' j), (A j) i q * x ⟨j, q⟩) = _
        rfl
      rw [hL, hR, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun b _ => by rw [Matrix.blockDiagonal'_apply_eq]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by
          rw [Matrix.blockDiagonal'_apply', dif_neg (Ne.symm ha), zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hsubMulVec : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
        (M : Matrix ι κ ℝ) (f : ι' → ι) (g : κ ≃ κ') (v : κ' → ℝ),
        (M.submatrix f ⇑(g.symm)).mulVec v = fun i => M.mulVec (fun k => v (g k)) (f i) := by
      intro ι κ ι' κ' _ _ _ _ M f g v
      funext i
      show (∑ j : κ', M (f i) (g.symm j) * v j) = ∑ k : κ, M (f i) k * v (g k)
      rw [← Equiv.sum_comp g.symm (fun k => M (f i) k * v (g k))]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hsumCast : ∀ {n k : ℕ} (h : n = k) (f : Fin k → ℝ),
        ∑ q : Fin n, f (Fin.cast h q) = ∑ q : Fin k, f q := by
      intro n k h f
      cases h
      rfl
    have hsum_split : ∀ (l : ℕ) (e : (Σ j : Fin m, Fin ((N' j).p l)) ≃ Fin (pN l))
        (f : Fin (pN l) → ℝ),
        ∑ a : Fin (pN l), f a
          = ∑ j : Fin m, ∑ q : Fin ((N' j).p l), f (e ⟨j, q⟩) := by
      intro l e f
      rw [(Equiv.sum_comp e f).symm, ← Finset.univ_sigma_univ, Finset.sum_sigma']
    have houtPos : 1 ≤ pN (L + 1) := by rw [hpN_last]
    have hlastOut : ∀ (Wm : Matrix (Fin (pN (L + 1))) (Fin (pN L)) ℝ)
        (bm : Fin (pN (L + 1)) → ℝ) (v : Fin (pN L) → ℝ),
        (∀ (j : Fin m) (q : Fin ((N' j).p L)),
          Wm ⟨0, houtPos⟩ (he L hL le_rfl ⟨j, q⟩)
            = (N' j).W L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) q) →
        bm ⟨0, houtPos⟩
          = ∑ j : Fin m, (N' j).b L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) →
        Wm.mulVec v ⟨0, houtPos⟩ + bm ⟨0, houtPos⟩
          = ∑ j : Fin m, (((N' j).W L).mulVec
                (fun q => v (he L hL le_rfl ⟨j, q⟩))
                (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩)
              + (N' j).b L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩)) := by
      intro Wm bm v hW hb
      have h1 : Wm.mulVec v ⟨0, houtPos⟩
          = ∑ a : Fin (pN L), Wm ⟨0, houtPos⟩ a * v a := rfl
      rw [h1, hsum_split L (he L hL le_rfl)
        (fun a => Wm ⟨0, houtPos⟩ a * v a), hb, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : (∑ q : Fin ((N' j).p L),
          Wm ⟨0, houtPos⟩ (he L hL le_rfl ⟨j, q⟩)
            * v (he L hL le_rfl ⟨j, q⟩))
          = ∑ q : Fin ((N' j).p L),
            ((N' j).W L) (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) q
              * v (he L hL le_rfl ⟨j, q⟩) :=
        Finset.sum_congr rfl fun q _ => by rw [hW j q]
      exact h2.trans rfl
    have hfirstWB : ∃ (Wm : Matrix (Fin (pN 1)) (Fin d) ℝ) (bm : Fin (pN 1) → ℝ),
        (∀ (j : Fin m) (i : Fin ((N' j).p 1)) (q : Fin d),
          Wm (he 1 le_rfl hL ⟨j, i⟩) q
            = (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q)) ∧
        (∀ (st : Σ j : Fin m, Fin ((N' j).p 1)),
          bm (he 1 le_rfl hL st) = (N' st.1).b 0 st.2) := by
      obtain ⟨Wm, hWm⟩ := hfirstW (he 1 le_rfl hL) rfl
      obtain ⟨bm, hbm⟩ := hfirstb (he 1 le_rfl hL) rfl
      exact ⟨Wm, bm, hWm, hbm⟩
    obtain ⟨Wlast, hWlast⟩ := hlastW (he L hL le_rfl) rfl
    obtain ⟨blast, hblast⟩ := hlastb
    obtain ⟨W0, b0, hW0ent, hb0ent⟩ := hfirstWB
    set Wf : (l : ℕ) → Matrix (Fin (pN (l + 1))) (Fin (pN l)) ℝ :=
      fun l => if h0 : l = 0 then h0 ▸ W0
        else if hL' : l = L then hL'.symm ▸ Wlast
        else if hmid : l + 1 ≤ L then
          (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l)).submatrix
            (fun a => (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) hmid).symm a)
            (fun b => (he l (lt_of_le_of_ne (Nat.zero_le l) (Ne.symm h0)) (le_of_lt hmid)).symm b)
        else 0 with hWfdef
    set bf : (l : ℕ) → Fin (pN (l + 1)) → ℝ :=
      fun l => if h0 : l = 0 then h0 ▸ b0
        else if hL' : l = L then hL'.symm ▸ blast
        else if hmid : l + 1 ≤ L then
          (fun a => (N' ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) hmid).symm a).1).b l
            ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) hmid).symm a).2)
        else 0 with hbfdef
    set N : LNN.FNNRep d L :=
      { p := pN, hp_pos := hpN_pos, hp_zero := hpN_zero, hp_last := hpN_last,
        W := Wf, b := bf } with hNdef
    have hNp : N.p = pN := rfl
    have hWf0 : N.W 0 = W0 := by
      show Wf 0 = W0
      rw [hWfdef]
      dsimp only
      rw [dif_pos rfl]
    have hbf0 : N.b 0 = b0 := by
      show bf 0 = b0
      rw [hbfdef]
      dsimp only
      rw [dif_pos rfl]
    have hWfL : N.W L = Wlast := by
      show Wf L = Wlast
      rw [hWfdef]
      dsimp only
      rw [dif_neg (ne_of_gt hL), dif_pos rfl]
    have hbfL : N.b L = blast := by
      show bf L = blast
      rw [hbfdef]
      dsimp only
      rw [dif_neg (ne_of_gt hL), dif_pos rfl]
    have hWfmid : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ L),
        N.W l = (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l)).submatrix
          (fun a => (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a)
          (fun b => (he l h1 (le_of_lt h2)).symm b) := by
      intro l h1 h2
      show Wf l = (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l)).submatrix
        (fun a => (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a)
        (fun b => (he l h1 (le_of_lt h2)).symm b)
      rw [hWfdef]
      dsimp only
      rw [dif_neg (ne_of_gt h1), dif_neg (ne_of_lt h2),
        dif_pos h2]
    have hbfmid : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ L),
        N.b l = fun a => (N' ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a).1).b l
          ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a).2 := by
      intro l h1 h2
      show bf l = fun a => (N' ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a).1).b l
        ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a).2
      rw [hbfdef]
      dsimp only
      rw [dif_neg (ne_of_gt h1), dif_neg (ne_of_lt h2),
        dif_pos h2]
    have hNW0 : ∀ (j : Fin m) (i : Fin ((N' j).p 1)) (q : Fin d),
        N.W 0 (he 1 le_rfl hL ⟨j, i⟩) q
          = (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q) := by
      rw [hWf0]
      exact hW0ent
    have hNb0 : ∀ (st : Σ j : Fin m, Fin ((N' j).p 1)),
        N.b 0 (he 1 le_rfl hL st) = (N' st.1).b 0 st.2 := by
      rw [hbf0]
      exact hb0ent
    have hNbmid : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ L)
        (st : Σ j : Fin m, Fin ((N' j).p (l + 1))),
        N.b l (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2 st) = (N' st.1).b l st.2 := by
      intro l h1 h2 st
      rw [hbfmid l h1 h2]
      exact congrArg (fun x : (Σ j : Fin m, Fin ((N' j).p (l + 1))) => (N' x.1).b l x.2)
        (Equiv.symm_apply_apply (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2) st)
    have hNpos : 1 ≤ N.p (L + 1) := by rw [hNp]; exact houtPos
    have hNWlast : ∀ (j : Fin m) (q : Fin ((N' j).p L)),
        N.W L ⟨0, hNpos⟩ (he L hL le_rfl ⟨j, q⟩)
          = (N' j).W L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) q := by
      rw [hWfL]
      exact hWlast
    have hNblast : N.b L ⟨0, hNpos⟩
        = ∑ j : Fin m, (N' j).b L (Fin.cast ((N' j).hp_last.symm) ⟨0, by decide⟩) := by
      rw [hbfL]
      exact hblast _
    have hNWmid_apply : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ L)
        (v : Fin (pN l) → ℝ) (j : Fin m) (i : Fin ((N' j).p (l + 1))),
        (N.W l).mulVec v (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2 ⟨j, i⟩)
          = ((N' j).W l).mulVec (fun q => v (he l h1 (le_of_lt h2) ⟨j, q⟩)) i := by
      intro l h1 h2 v j i
      have hsub := hsubMulVec (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l))
        (fun a => (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm a)
        (he l h1 (le_of_lt h2)) v
      rw [hWfmid l h1 h2, hsub]
      show (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l)).mulVec
          (fun k => v (he l h1 (le_of_lt h2) k))
          ((he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2).symm
            (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2 ⟨j, i⟩)) = _
      rw [Equiv.symm_apply_apply]
      exact hblockMul (fun j => (N' j).p (l + 1)) (fun j => (N' j).p l)
        (fun j => (N' j).W l) (fun k => v (he l h1 (le_of_lt h2) k)) j i
    have hNW0_apply : ∀ (j : Fin m) (u : Fin ((N' j).p 0) → ℝ) (i : Fin ((N' j).p 1)),
        (N.W 0).mulVec (fun q => u (Fin.cast ((N' j).hp_zero.symm) q))
            (he 1 le_rfl hL ⟨j, i⟩) = ((N' j).W 0).mulVec u i := by
      intro j u i
      have hR : ((N' j).W 0).mulVec u i
          = ∑ q : Fin d, (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q)
              * u (Fin.cast ((N' j).hp_zero.symm) q) := by
        show (∑ q' : Fin ((N' j).p 0), (N' j).W 0 i q' * u q') = _
        rw [← hsumCast ((N' j).hp_zero.symm) (fun q' => (N' j).W 0 i q' * u q')]
      rw [hR]
      show (∑ q : Fin d, (N.W 0) (he 1 le_rfl hL ⟨j, i⟩) q
          * u (Fin.cast ((N' j).hp_zero.symm) q)) = _
      exact Finset.sum_congr rfl fun q _ => by rw [hNW0 j i q]
    have hbase : ∀ (x : Fin d → ℝ) (j : Fin m) (i : Fin ((N' j).p 1)),
        N.evalAux (fun a => x (Fin.cast hpN_zero a)) 1 (he 1 le_rfl hL ⟨j, i⟩)
          = (N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) 1 i := by
      intro x j i
      show (N.W 0).mulVec (fun q => max (x (Fin.cast hpN_zero q)) 0)
            (he 1 le_rfl hL ⟨j, i⟩) + N.b 0 (he 1 le_rfl hL ⟨j, i⟩)
          = ((N' j).W 0).mulVec (fun q => max (x (Fin.cast ((N' j).hp_zero) q)) 0) i
            + (N' j).b 0 i
      rw [hNb0 ⟨j, i⟩]
      show (N.W 0).mulVec (fun q => (fun q' => max (x (Fin.cast ((N' j).hp_zero) q')) 0)
              (Fin.cast ((N' j).hp_zero.symm) q))
            (he 1 le_rfl hL ⟨j, i⟩) + (N' j).b 0 i
          = ((N' j).W 0).mulVec (fun q => max (x (Fin.cast ((N' j).hp_zero) q)) 0) i
            + (N' j).b 0 i
      rw [hNW0_apply j (fun q => max (x (Fin.cast ((N' j).hp_zero) q)) 0) i]
    have hstate : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ L) (x : Fin d → ℝ) (j : Fin m)
        (i : Fin ((N' j).p l)),
        N.evalAux (fun a => x (Fin.cast hpN_zero a)) l (he l h1 h2 ⟨j, i⟩)
          = (N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) l i := by
      intro l
      induction l with
      | zero =>
        intro h1
        exact absurd h1 (by decide : ¬ (1 ≤ 0))
      | succ k ih =>
        intro h1 h2 x j i
        by_cases hk : k = 0
        · subst hk
          exact hbase x j i
        · have hk1 : 1 ≤ k := by omega
          have hkL : k ≤ L := le_of_lt h2
          change (N.W k).mulVec (fun a => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) k a) 0)
              (he (k + 1) h1 h2 ⟨j, i⟩) + N.b k (he (k + 1) h1 h2 ⟨j, i⟩)
            = ((N' j).W k).mulVec
                (fun q => max ((N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) k q) 0) i
              + (N' j).b k i
          rw [hNWmid_apply k hk1 h2
              (fun a => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) k a) 0) j i,
            hNbmid k hk1 h2 ⟨j, i⟩,
            show (fun q => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) k
                (he k hk1 hkL ⟨j, q⟩)) 0)
              = (fun q => max ((N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) k q) 0)
              from by funext q; rw [ih hk1 hkL x j q]]
    have hNtoFunFun : ∀ (x : Fin d → ℝ), N.toFun x = ∑ j : Fin m, (N' j).toFun x := by
      intro x
      show N.evalAux (fun a => x (Fin.cast hpN_zero a)) (L + 1) ⟨0, hNpos⟩
          = ∑ j : Fin m, (N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) (L + 1)
              (Fin.cast ((N' j).hp_last.symm) (0 : Fin 1))
      rw [show N.evalAux (fun a => x (Fin.cast hpN_zero a)) (L + 1) ⟨0, hNpos⟩
          = (N.W L).mulVec (fun a => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) L a) 0)
              ⟨0, hNpos⟩
            + N.b L ⟨0, hNpos⟩ from rfl,
        hlastOut (N.W L) (N.b L)
          (fun a => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) L a) 0) hNWlast hNblast]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun q => max (N.evalAux (fun a => x (Fin.cast hpN_zero a)) L
              (he L hL le_rfl ⟨j, q⟩)) 0)
          = (fun q => max ((N' j).evalAux (fun a => x (Fin.cast ((N' j).hp_zero) a)) L q) 0)
          from by funext q; rw [hstate L hL le_rfl x j q]]
      rfl
    have hNtoFun : N.toFun = (fun x : Fin d → ℝ => ∑ j : Fin m, (N' j).toFun x) := by
      funext x
      exact hNtoFunFun x
    have hprod : N.rho ≤ (m : ℝ) * G := by
      have h0 : N.ssnpLayer 0 ≤ Real.sqrt (m : ℝ) * G ^ (1 / ((L : ℝ) + 1)) := by
        have hvf : N.vertexFam 1 = idxFamily (N.W 0) (N.b 0) := by
          rw [show N.vertexFam 1 = (if 1 = L + 1 then {Finset.univ}
            else N.vertexFamAux 1) from rfl, if_neg (by omega)]
          rfl
        have hvf0 : N.vertexFam 0 = {Finset.univ} := by
          rw [show N.vertexFam 0 = (if 0 = L + 1 then {Finset.univ}
            else N.vertexFamAux 0) from rfl, if_neg (by omega)]
          rfl
        have hcolcast : ∀ (n k1 k2 : ℕ) (h : k1 = k2) (M : Matrix (Fin n) (Fin k1) ℝ)
            (I : Finset (Fin n)),
            subOpNorm (fun i q => M i (Fin.cast h.symm q)) I Finset.univ
              = subOpNorm M I Finset.univ := by
          intro n k1 k2 h M I
          cases h
          rfl
        have hconv : ∀ (j : Fin m) (Ij : Finset (Fin ((N' j).p 1))),
            Ij ∈ idxFamily (fun i q => (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q))
              ((N' j).b 0) → Ij ∈ idxFamily ((N' j).W 0) ((N' j).b 0) := by
          intro j Ij hIj
          simp only [idxFamily, Finset.mem_filter] at hIj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          intro i hi i2 hi2 hne hcon
          exact hIj.2 i hi i2 hi2 hne
            ⟨fun q => hcon.1 (Fin.cast ((N' j).hp_zero.symm) q), hcon.2⟩
        have hblock : ∀ (j : Fin m) (Ij : Finset (Fin ((N' j).p 1))),
            Ij ∈ idxFamily (fun i q => (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q))
              ((N' j).b 0) → subOpNorm (fun i q => (N' j).W 0 i
                (Fin.cast ((N' j).hp_zero.symm) q)) Ij Finset.univ
              ≤ G ^ (1 / ((L : ℝ) + 1)) := by
          intro j Ij hIj
          rw [hcolcast ((N' j).p 1) ((N' j).p 0) d ((N' j).hp_zero) ((N' j).W 0) Ij]
          have hbv : (N' j).vertexFam 1 = idxFamily ((N' j).W 0) ((N' j).b 0) := by
            rw [show (N' j).vertexFam 1 = (if 1 = L + 1 then {Finset.univ}
              else (N' j).vertexFamAux 1) from rfl, if_neg (by omega)]
            rfl
          have hbv0 : (N' j).vertexFam 0 = {Finset.univ} := by
            rw [show (N' j).vertexFam 0 = (if 0 = L + 1 then {Finset.univ}
              else (N' j).vertexFamAux 0) from rfl, if_neg (by omega)]
            rfl
          have h1 : Ij ∈ (N' j).vertexFam 1 := by
            rw [hbv]
            exact hconv j Ij hIj
          have h2 : Finset.univ ∈ (N' j).vertexFam 0 := by
            rw [hbv0]
            exact Finset.mem_singleton_self _
          exact le_trans (hle_sup (N' j) 0 Ij Finset.univ h1 h2) (hlayer j 0 (by omega))
        show sSup {r : ℝ | ∃ I ∈ N.vertexFam 1, ∃ J ∈ N.vertexFam 0,
          r = subOpNorm (N.W 0) I J} ≤ Real.sqrt (m : ℝ) * G ^ (1 / ((L : ℝ) + 1))
        refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) hBnonneg)
        rintro r ⟨I, hI, J, hJ, rfl⟩
        rw [hvf] at hI
        rw [hvf0] at hJ
        rw [Finset.mem_singleton.mp hJ]
        exact statopia_math_node_4225584971_5efcaa95 m (pN 1) d
          (fun j => (N' j).p 1)
          (fun j i q => (N' j).W 0 i (Fin.cast ((N' j).hp_zero.symm) q))
          (fun j => (N' j).b 0) (he 1 le_rfl hL) (N.W 0) (N.b 0) I
          (G ^ (1 / ((L : ℝ) + 1))) hBnonneg
          (fun j i q => hNW0 j i q) (fun j i => hNb0 ⟨j, i⟩) hI hblock
      have hmid : ∀ l : ℕ, 1 ≤ l → l < L → N.ssnpLayer l ≤ G ^ (1 / ((L : ℝ) + 1)) := by
        intro l hl1 hlL
        cases l with
        | zero => omega
        | succ k =>
          have hk1 : 1 ≤ k + 1 := by omega
          have hk2 : k + 1 + 1 ≤ L := by omega
          have hvf1 : N.vertexFam (k + 1 + 1) = idxFamily (N.W (k + 1)) (N.b (k + 1)) := by
            rw [show N.vertexFam (k + 1 + 1) = (if k + 1 + 1 = L + 1 then {Finset.univ}
              else N.vertexFamAux (k + 1 + 1)) from rfl, if_neg (by omega)]
            rfl
          have hvf0 : N.vertexFam (k + 1) = idxFamily (N.W k) (N.b k) := by
            rw [show N.vertexFam (k + 1) = (if k + 1 = L + 1 then {Finset.univ}
              else N.vertexFamAux (k + 1)) from rfl, if_neg (by omega)]
            rfl
          have hrowdiag : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l + 1 ≤ L) (j : Fin m)
              (i : Fin ((N' j).p (l + 1))) (a : Fin (pN l)),
              N.W l (he (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h2 ⟨j, i⟩) a
                = (Matrix.blockDiagonal' (fun j : Fin m => (N' j).W l)) ⟨j, i⟩
                    ((he l h1 (le_of_lt h2)).symm a) := by
            intro l h1 h2 j i a
            rw [hWfmid l h1 h2]
            simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
          show sSup {r : ℝ | ∃ I ∈ N.vertexFam (k + 1 + 1), ∃ J ∈ N.vertexFam (k + 1),
            r = subOpNorm (N.W (k + 1)) I J} ≤ G ^ (1 / ((L : ℝ) + 1))
          refine Real.sSup_le ?_ hBnonneg
          rintro r ⟨I, hI, J, hJ, rfl⟩
          rw [hvf1] at hI
          rw [hvf0] at hJ
          have hrow : ∀ (j : Fin m) (i1 i2 : Fin ((N' j).p (k + 1))),
              (∀ q : Fin ((N' j).p k), (N' j).W k i1 q = - (N' j).W k i2 q) →
              ∀ a : Fin (pN k),
                N.W k (he (k + 1) hk1 (le_of_lt hk2) ⟨j, i1⟩) a
                  = - N.W k (he (k + 1) hk1 (le_of_lt hk2) ⟨j, i2⟩) a := by
            intro j i1 i2 hC a
            by_cases hk : k = 0
            · subst hk
              have e1 : N.W 0 ((he (0 + 1) hk1 (le_of_lt hk2)) ⟨j, i1⟩) a
                  = (N' j).W 0 i1 (Fin.cast ((N' j).hp_zero.symm) a) := hNW0 j i1 a
              have e2 : N.W 0 ((he (0 + 1) hk1 (le_of_lt hk2)) ⟨j, i2⟩) a
                  = (N' j).W 0 i2 (Fin.cast ((N' j).hp_zero.symm) a) := hNW0 j i2 a
              rw [e1, e2, hC (Fin.cast ((N' j).hp_zero.symm) a)]
            · have hk1' : 1 ≤ k := by omega
              have hkn : k + 1 ≤ L := by omega
              show N.W k (he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkn ⟨j, i1⟩) a
                = - N.W k (he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkn ⟨j, i2⟩) a
              rw [hrowdiag k hk1' hkn j i1 a, hrowdiag k hk1' hkn j i2 a]
              generalize hst : ((he k hk1' (le_of_lt hkn)).symm a) = st
              obtain ⟨j', q'⟩ := st
              by_cases hj : j' = j
              · subst hj
                rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
                exact hC q'
              · rw [Matrix.blockDiagonal'_apply_ne (fun j : Fin m => (N' j).W k) i1 q' (Ne.symm hj),
                  Matrix.blockDiagonal'_apply_ne (fun j : Fin m => (N' j).W k) i2 q' (Ne.symm hj),
                  neg_zero]
          have hbias : ∀ (j : Fin m) (i : Fin ((N' j).p (k + 1))),
              N.b k (he (k + 1) hk1 (le_of_lt hk2) ⟨j, i⟩) = (N' j).b k i := by
            intro j i
            by_cases hk : k = 0
            · subst hk
              exact hNb0 ⟨j, i⟩
            · have hk1' : 1 ≤ k := by omega
              have hkn : k + 1 ≤ L := by omega
              show N.b k (he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkn ⟨j, i⟩) = (N' j).b k i
              exact hNbmid k hk1' hkn ⟨j, i⟩
          have hblock : ∀ (j : Fin m) (Ij : Finset (Fin ((N' j).p (k + 1 + 1))))
              (Jj : Finset (Fin ((N' j).p (k + 1)))),
              Ij ∈ idxFamily ((N' j).W (k + 1)) ((N' j).b (k + 1)) →
              Jj ∈ idxFamily ((N' j).W k) ((N' j).b k) →
              subOpNorm ((N' j).W (k + 1)) Ij Jj ≤ G ^ (1 / ((L : ℝ) + 1)) := by
            intro j Ij Jj hIj hJj
            have hbv1 : (N' j).vertexFam (k + 1 + 1)
                = idxFamily ((N' j).W (k + 1)) ((N' j).b (k + 1)) := by
              rw [show (N' j).vertexFam (k + 1 + 1) = (if k + 1 + 1 = L + 1 then {Finset.univ}
                else (N' j).vertexFamAux (k + 1 + 1)) from rfl, if_neg (by omega)]
              rfl
            have hbv0 : (N' j).vertexFam (k + 1) = idxFamily ((N' j).W k) ((N' j).b k) := by
              rw [show (N' j).vertexFam (k + 1) = (if k + 1 = L + 1 then {Finset.univ}
                else (N' j).vertexFamAux (k + 1)) from rfl, if_neg (by omega)]
              rfl
            rw [← hbv1] at hIj
            rw [← hbv0] at hJj
            exact le_trans (hle_sup (N' j) (k + 1) Ij Jj hIj hJj) (hlayer j (k + 1) (by omega))
          have hI' : I ∈ idxFamily ((Matrix.blockDiagonal' (fun j : Fin m => (N' j).W (k + 1))).submatrix
              (fun a => (he (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (k + 1))) hk2).symm a)
              (fun b => (he (k + 1) hk1 (le_of_lt hk2)).symm b))
              (fun a => (N' ((he (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (k + 1))) hk2).symm a).1).b (k + 1)
                ((he (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (k + 1))) hk2).symm a).2) := by
            rw [← hWfmid (k + 1) hk1 hk2, ← hbfmid (k + 1) hk1 hk2]
            exact hI
          have hres : subOpNorm ((Matrix.blockDiagonal' (fun j : Fin m => (N' j).W (k + 1))).submatrix
              (fun a => (he (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (k + 1))) hk2).symm a)
              (fun b => (he (k + 1) hk1 (le_of_lt hk2)).symm b)) I J
              ≤ G ^ (1 / ((L : ℝ) + 1)) :=
            statopia_math_node_2258710172_db7e6de4
              m (pN (k + 1 + 1)) (pN (k + 1)) (pN k)
              (fun j => (N' j).p (k + 1 + 1)) (fun j => (N' j).p (k + 1)) (fun j => (N' j).p k)
              (fun j => (N' j).W (k + 1)) (fun j => (N' j).b (k + 1))
              (fun j => (N' j).W k) (fun j => (N' j).b k)
              (he (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (k + 1))) hk2)
              (he (k + 1) hk1 (le_of_lt hk2))
              (N.W k) (N.b k) I J (G ^ (1 / ((L : ℝ) + 1)))
              hBnonneg hrow hbias hI' hJ hblock
          rwa [← hWfmid (k + 1) hk1 hk2] at hres
      have hlast : N.ssnpLayer L ≤ Real.sqrt (m : ℝ) * G ^ (1 / ((L : ℝ) + 1)) := by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hvf1 : N.vertexFam (k + 1 + 1) = {Finset.univ} := by
          rw [show N.vertexFam (k + 1 + 1) = (if k + 1 + 1 = k + 1 + 1 then {Finset.univ}
            else N.vertexFamAux (k + 1 + 1)) from rfl, if_pos rfl]
        have hvf0 : N.vertexFam (k + 1) = idxFamily (N.W k) (N.b k) := by
          rw [show N.vertexFam (k + 1) = (if k + 1 = k + 1 + 1 then {Finset.univ}
            else N.vertexFamAux (k + 1)) from rfl, if_neg (by omega)]
          rfl
        have htrans : ∀ (n1 n2 : ℕ) (hn : n1 = 1) (M : Matrix (Fin n1) (Fin n2) ℝ)
            (J0 : Finset (Fin n2)),
            subOpNorm (fun (i : Fin 1) b => M (Fin.cast hn.symm i) b) Finset.univ J0
              = subOpNorm M Finset.univ J0 := by
          intro n1 n2 hn M J0
          cases hn
          rfl
        show sSup {r : ℝ | ∃ I ∈ N.vertexFam (k + 1 + 1), ∃ J ∈ N.vertexFam (k + 1),
          r = subOpNorm (N.W (k + 1)) I J}
          ≤ Real.sqrt (m : ℝ) * G ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
        refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) hBnonneg)
        rintro r ⟨I, hI, J, hJ, rfl⟩
        rw [hvf1] at hI
        rw [hvf0] at hJ
        rw [Finset.mem_singleton.mp hI]
        rw [← htrans (pN (k + 1 + 1)) (pN (k + 1)) hpN_last (N.W (k + 1)) J]
        have hrow : ∀ (j : Fin m) (i1 i2 : Fin ((N' j).p (k + 1))),
            (∀ q, (N' j).W k i1 q = - (N' j).W k i2 q) →
            ∀ a : Fin (pN k), N.W k ((he (k + 1) hk1 le_rfl) ⟨j, i1⟩) a
              = - N.W k ((he (k + 1) hk1 le_rfl) ⟨j, i2⟩) a := by
          intro j i1 i2 hC a
          by_cases hk0 : k = 0
          · subst hk0
            have e1 : N.W 0 ((he (0 + 1) hk1 le_rfl) ⟨j, i1⟩) a
                = (N' j).W 0 i1 (Fin.cast ((N' j).hp_zero.symm) a) := hNW0 j i1 a
            have e2 : N.W 0 ((he (0 + 1) hk1 le_rfl) ⟨j, i2⟩) a
                = (N' j).W 0 i2 (Fin.cast ((N' j).hp_zero.symm) a) := hNW0 j i2 a
            rw [e1, e2, hC (Fin.cast ((N' j).hp_zero.symm) a)]
          · have hk1' : 1 ≤ k := by omega
            show N.W k ((he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (le_refl (k + 1))) ⟨j, i1⟩) a
              = - N.W k ((he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (le_refl (k + 1))) ⟨j, i2⟩) a
            rw [hWfmid k hk1' (le_refl (k + 1))]
            simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
            generalize hst : ((he k hk1' (le_of_lt (le_refl (k + 1)))).symm a) = st
            obtain ⟨j', q'⟩ := st
            by_cases hj : j' = j
            · subst hj
              rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
              exact hC q'
            · rw [Matrix.blockDiagonal'_apply_ne (fun j : Fin m => (N' j).W k) i1 q' (Ne.symm hj),
                Matrix.blockDiagonal'_apply_ne (fun j : Fin m => (N' j).W k) i2 q' (Ne.symm hj),
                neg_zero]
        have hbias : ∀ (j : Fin m) (i : Fin ((N' j).p (k + 1))),
            N.b k ((he (k + 1) hk1 le_rfl) ⟨j, i⟩) = (N' j).b k i := by
          intro j i
          by_cases hk0 : k = 0
          · subst hk0
            exact hNb0 ⟨j, i⟩
          · have hk1' : 1 ≤ k := by omega
            show N.b k ((he (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (le_refl (k + 1))) ⟨j, i⟩)
              = (N' j).b k i
            exact hNbmid k hk1' (le_refl (k + 1)) ⟨j, i⟩
        refine statopia_math_node_1303994617_dd4a6899 m (pN (k + 1))
          (fun j => (N' j).p (k + 1))
          (fun j i q => (N' j).W (k + 1) (Fin.cast ((N' j).hp_last.symm) i) q)
          (he (k + 1) hk1 le_rfl)
          (fun (i : Fin 1) b => N.W (k + 1) (Fin.cast hpN_last.symm i) b)
          J _ hBnonneg (fun j q => hNWlast j q) ?_
        intro j
        refine le_trans (le_of_eq (htrans ((N' j).p (k + 1 + 1)) ((N' j).p (k + 1))
          ((N' j).hp_last) ((N' j).W (k + 1))
          (Finset.univ.filter (fun q => (he (k + 1) hk1 le_rfl) ⟨j, q⟩ ∈ J)))) ?_
        have hIu : Finset.univ ∈ (N' j).vertexFam (k + 1 + 1) := by
          rw [show (N' j).vertexFam (k + 1 + 1) = {Finset.univ} from by
            rw [show (N' j).vertexFam (k + 1 + 1) = (if k + 1 + 1 = k + 1 + 1 then {Finset.univ}
              else (N' j).vertexFamAux (k + 1 + 1)) from rfl, if_pos rfl]]
          exact Finset.mem_singleton_self _
        have hK : Finset.univ.filter (fun q => (he (k + 1) hk1 le_rfl) ⟨j, q⟩ ∈ J)
            ∈ (N' j).vertexFam (k + 1) := by
          rw [show (N' j).vertexFam (k + 1) = idxFamily ((N' j).W k) ((N' j).b k) from by
            rw [show (N' j).vertexFam (k + 1) = (if k + 1 = k + 1 + 1 then {Finset.univ}
              else (N' j).vertexFamAux (k + 1)) from rfl, if_neg (by omega)]
            rfl]
          simp only [idxFamily, Finset.mem_filter] at hJ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          intro i1 hi1 i2 hi2 hne hcon
          exact hJ.2 _ hi1.2 _ hi2.2
            (fun heq => hne (Fin.ext (congrArg
              (fun x : (Σ j : Fin m, Fin ((N' j).p (k + 1))) => (x.2).val)
              ((he (k + 1) hk1 le_rfl).injective heq))))
            ⟨fun a => hrow j i1 i2 hcon.1 a, by rw [hbias j i1, hbias j i2]; exact hcon.2⟩
        exact le_trans (hle_sup (N' j) (k + 1) Finset.univ _ hIu hK) (hlayer j (k + 1) le_rfl)
      have hL1 : L - 1 + 1 = L := by omega
      have hres : (∏ l ∈ Finset.range (L - 1), N.ssnpLayer (l + 1))
          ≤ (G ^ (1 / ((L : ℝ) + 1))) ^ (L - 1) := by
        have h1 : (∏ l ∈ Finset.range (L - 1), N.ssnpLayer (l + 1))
            ≤ ∏ l ∈ Finset.range (L - 1), G ^ (1 / ((L : ℝ) + 1)) := by
          refine Finset.prod_le_prod (fun l _ => hssnn N (l + 1)) ?_
          intro l hl
          have hl' : l < L - 1 := Finset.mem_range.mp hl
          exact hmid (l + 1) (by omega) (by omega)
        simpa using h1
      have hsplit : N.rho = (N.ssnpLayer 0 * (∏ l ∈ Finset.range (L - 1), N.ssnpLayer (l + 1)))
          * N.ssnpLayer L := by
        rw [show N.rho = ∏ l ∈ Finset.range (L + 1), N.ssnpLayer l from rfl,
          Finset.prod_range_succ,
          show Finset.range L = Finset.range (L - 1 + 1) from by rw [hL1],
          Finset.prod_range_succ']
        ring
      rw [hsplit]
      have hsm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hp2 : (G ^ (1 / ((L : ℝ) + 1))) ^ (L - 1) * G ^ (1 / ((L : ℝ) + 1))
          * G ^ (1 / ((L : ℝ) + 1)) = (G ^ (1 / ((L : ℝ) + 1))) ^ (L + 1) := by
        rw [← pow_succ, ← pow_succ, hL1]
      refine le_trans (mul_le_mul (mul_le_mul h0 hres
        (Finset.prod_nonneg fun l _ => hssnn N (l + 1))
        (mul_nonneg (Real.sqrt_nonneg _) hBnonneg)) hlast (hssnn N L)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBnonneg) (pow_nonneg hBnonneg _)))
        (le_of_eq ?_)
      calc ((Real.sqrt (m : ℝ) * G ^ (1 / ((L : ℝ) + 1)))
              * (G ^ (1 / ((L : ℝ) + 1))) ^ (L - 1))
            * (Real.sqrt (m : ℝ) * G ^ (1 / ((L : ℝ) + 1)))
          = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))
              * ((G ^ (1 / ((L : ℝ) + 1))) ^ (L - 1) * G ^ (1 / ((L : ℝ) + 1))
                * G ^ (1 / ((L : ℝ) + 1))) := by ring
        _ = (m : ℝ) * (G ^ (1 / ((L : ℝ) + 1))) ^ (L + 1) := by rw [hsm, hp2]
        _ = (m : ℝ) * G := by rw [hpowbig]
    exact ⟨N, hNtoFun, hpN_width_abs N hNp, hprod⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := hcomb
  refine ⟨N, ?_, hN2, hN3⟩
  · rw [hN1]
    funext x
    exact Finset.sum_congr rfl fun j _ => by rw [htoFun j]
  /- @proof-region region.target-node.session.85145b1ae68e883e end -/

end Statlib.Imported

