import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41
set_option maxHeartbeats 1000000

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_4_1_thm_lnn_holder_approx (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, ∃ Wapp : ℕ, ∃ Gapp : ℝ,
      1 ≤ C ∧ 1 ≤ Wapp ∧ 1 ≤ Gapp ∧
      ∀ B0 : ℝ, 0 ≤ B0 →
        ∀ f : (Fin d → ℝ) → ℝ, LNN.holderClass d s B0 f →
          ∀ D : ℕ, 1 ≤ D →
            ∃ N : LNN.FNNRep d
                (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
              N.width ≤ Wapp ∧
              N.rho ≤ max 1 B0 * Gapp ∧
              LNN.supNormOn (LNN.cube d) (fun x => f x - N.toFun x) ≤
                C * B0 * (D : ℝ) ^ (-(s / (d : ℝ)))
:= by
  /- @proof-region region.root.3441410e45c5 begin -/
  classical
  obtain ⟨A₀, hA₀, c₀, hc₀, H3⟩ :=
    PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.paper_2a10a4b6c0e543228f8b96c35c324207 d hd
  obtain ⟨C₀, hC₀, G₀, hG₀, H3'⟩ := H3 s hs
  obtain ⟨A₁, c₁, hA₁, hc₁, H4⟩ :=
    PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.paper_65d8fbb029ad4463a86415def759b52e d hd s hs
  obtain ⟨A₂, c₂, W₂, Γ, hA₂, hc₂, hW₂, hΓ, H5⟩ :=
    PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported.paper_9d36a24ba0204bbdb87808c7b65712b0 d (Nat.zero_lt_one.trans_le hd) s hs
  obtain ⟨Cqe, hCqe, H2⟩ := statopia_math_node_125374443_2bad8109 d hd s hs
  let u : ℕ := Nat.ceil s - 1
  let high : Finset (Fin d → ℕ) :=
    (Fintype.piFinset (fun _ : Fin d => Finset.range (u + 1))).filter
      (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ u)
  let m : ℕ := 1 + min u d + high.card
  let Ad : ℝ := max A₀ A₁
  let cd : ℝ := min c₀ c₁
  let κ₅ : ℝ := max 0 (Real.logb 2 ((2 : ℝ) ^ (3 * d + 2) *
    ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ)))
  let κ₆ : ℝ := max 0 (Real.logb 2 ((2 : ℝ) ^ (d + 2)))
  let C₃ : ℝ := max (max (max Ad A₂) (max 2 (s * (2 : ℝ) ^ d / cd)))
    (max ((s + κ₅) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + κ₆) / c₂))
  let C₅ : ℝ := max 1 (max C₀ (max ((2 : ℝ) ^ (3 * d + 2) *
    ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ))
    ((2 : ℝ) ^ (d + 2))))
  let C₆ : ℝ := (m : ℝ) * C₅
  let C : ℝ := max 1 (max ((2 : ℝ) ^ (d + 1) * C₃) (Real.rpow 2 s * (Cqe + C₆)))
  let Wstar : ℕ := max 1 (max (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.W0 d)
    (max (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Wd d) W₂))
  let Wapp : ℕ := m * Wstar + d + 1
  let Gstar : ℝ := max 1 (max G₀ (max
    (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Gds d s) Γ))
  let Gapp : ℝ := (m : ℝ) * Gstar
  have hm1 : 1 ≤ m :=
    Nat.le_trans (Nat.le_add_right 1 (min u d)) (Nat.le_add_right (1 + min u d) high.card)
  have hWstar1 : 1 ≤ Wstar := le_max_left _ _
  have hGstar1 : 1 ≤ Gstar := le_max_left _ _
  
  have hs_one : (1 : ℝ) < s := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hs_pos : (0 : ℝ) < s := lt_trans zero_lt_one hs_one
  have hu1 : 1 ≤ u := by
    have h2 : (1 : ℕ) < Nat.ceil s := by
      have h3 : (1 : ℝ) < (Nat.ceil s : ℝ) := lt_of_lt_of_le hs_one (Nat.le_ceil s)
      exact_mod_cast h3
    show 1 ≤ Nat.ceil s - 1
    omega
  
  have hmp : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hWstar_pos : 0 < Wstar := Nat.lt_of_lt_of_le Nat.zero_lt_one hWstar1
  have hGstar_pos : 0 < Gstar := lt_of_lt_of_le zero_lt_one hGstar1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcube_ne : (LNN.cube d).Nonempty :=
    ⟨fun _ => 0, by
      intro i _
      exact ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
  have supNormOn_congr : ∀ g h : (Fin d → ℝ) → ℝ,
      (∀ x ∈ LNN.cube d, g x = h x) →
      LNN.supNormOn (LNN.cube d) g = LNN.supNormOn (LNN.cube d) h := by
    intro g h hgh
    have himg : (fun x => |g x|) '' LNN.cube d = (fun x => |h x|) '' LNN.cube d := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp only [hgh x hx]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp only [hgh x hx]⟩
    exact congrArg sSup himg
  have hbdd_congr : ∀ (G H : (Fin d → ℝ) → ℝ), (∀ x ∈ LNN.cube d, G x = H x) →
      (BddAbove ((fun x => |G x|) '' LNN.cube d) ↔
        BddAbove ((fun x => |H x|) '' LNN.cube d)) := by
    intro G H hGH
    have himg : (fun x => |G x|) '' LNN.cube d = (fun x => |H x|) '' LNN.cube d := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp only [hGH x hx]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp only [hGH x hx]⟩
    rw [himg]
  have hzero_sup : LNN.supNormOn (LNN.cube d) (fun _ => (0 : ℝ)) = 0 := by
    have himg : (fun x => |(fun _ => (0 : ℝ)) x|) '' LNN.cube d = ({0} : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp
      · rintro rfl
        obtain ⟨x, hx⟩ := hcube_ne
        exact ⟨x, hx, by simp⟩
    show sSup ((fun x => |(fun _ => (0 : ℝ)) x|) '' LNN.cube d) = 0
    rw [himg]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, Set.mem_singleton 0⟩ ?_
      rintro b rfl
      exact le_refl 0
    · refine le_csSup ⟨0, ?_⟩ (Set.mem_singleton 0)
      rintro b rfl
      exact le_refl 0
  have hcube_Icc : LNN.cube d = Set.Icc (0 : Fin d → ℝ) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨Pi.le_def.mpr (fun i => (hx i (Set.mem_univ i)).1),
        Pi.le_def.mpr (fun i => (hx i (Set.mem_univ i)).2)⟩
    · intro hx i _
      exact ⟨Pi.le_def.mp hx.1 i, Pi.le_def.mp hx.2 i⟩
  refine ⟨C, Wapp, Gapp, le_max_left _ _, ?_, ?_, ?_⟩
  · show 1 ≤ m * Wstar + d + 1
    have : 0 < m * Wstar := Nat.mul_pos hm1 hWstar1
    omega
  · show 1 ≤ (m : ℝ) * Gstar
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [hmR, hGstar1]
  have hC_A : (2 : ℝ) ^ (d + 1) * C₃ ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_B : Real.rpow 2 s * (Cqe + C₆) ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hWapp_d : d ≤ Wapp := by
    show d ≤ m * Wstar + d + 1
    omega
  have hGapp_pos : 0 < Gapp := by
    show 0 < (m : ℝ) * Gstar
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [hmR, hGstar1]
  · intro B0 hB0 f hf D hD
    have hmultiDeriv_zero : ∀ g : (Fin d → ℝ) → ℝ,
        LNN.multiDeriv (0 : Fin d → ℕ) (LNN.cube d) g = g := by
      intro g
      have key : ∀ l : List (Fin d),
          l.foldr (fun k h => ((LNN.partialWithin k (LNN.cube d))^[(0 : Fin d → ℕ) k]) h) g = g := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih => exact ih
      exact key (List.finRange d)
    have hderiv0_le : LNN.supNormOn (LNN.cube d) f ≤ B0 := by
      have hf' := hf
      simp only [LNN.holderClass] at hf'
      have h := hf'.2.1 (0 : Fin d → ℕ) (by simp)
      simpa only [hmultiDeriv_zero f] using h
    have hzero_of_B0 : B0 = 0 → ∀ x ∈ LNN.cube d, f x = 0 := by
      intro hB0zero x hx
      have hcont : ContinuousOn f (LNN.cube d) := by
        have h := hf
        simp only [LNN.holderClass] at h
        exact fun y hy => (h.1 y hy).continuousWithinAt
      have hcompact : IsCompact (LNN.cube d) := by
        rw [hcube_Icc]
        exact isCompact_Icc
      have hbd : BddAbove ((fun z => |f z|) '' LNN.cube d) :=
        hcompact.bddAbove_image hcont.abs
      have hle : |f x| ≤ LNN.supNormOn (LNN.cube d) f :=
        le_csSup hbd ⟨x, hx, rfl⟩
      have h0 : |f x| ≤ 0 := by
        rw [← hB0zero]
        exact le_trans hle hderiv0_le
      exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg (f x)))
    have hmax1 : (1 : ℝ) ≤ max 1 B0 := le_max_left _ _
    have hGapp_le_max : Gapp ≤ max 1 B0 * Gapp := by
      have h0 : (0 : ℝ) ≤ Gapp := le_of_lt hGapp_pos
      have h := le_mul_of_one_le_right (a := Gapp) h0 hmax1
      calc Gapp ≤ Gapp * (max 1 B0) := h
        _ = max 1 B0 * Gapp := by ring
    let J : ℕ := max 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat
    have hJ1 : 1 ≤ J := le_max_left _ _
    have h2D : (1 : ℝ) < 2 * (D : ℝ) := by
      have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have hlog : 0 < Real.logb 2 (2 * (D : ℝ)) := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hl : 0 < Real.log (2 * (D : ℝ)) := Real.log_pos h2D
      simp only [Real.logb]
      exact div_pos hl hl2
    have hL_pos : 0 < C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      exact mul_pos (mul_pos hC_pos hDpos) hlog
    have hL1 : 1 ≤ Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) :=
      Nat.ceil_pos.mpr hL_pos
    have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    have hKpos : (0 : ℝ) < (2 : ℝ) ^ J := lt_of_lt_of_le zero_lt_one hK1
    have hW0le :
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.W0 d
          ≤ Wstar :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hWdle :
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Wd d
          ≤ Wstar :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hW2le : W₂ ≤ Wstar :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hG0le : G₀ ≤ Gstar :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hGdsle :
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Gds d s
          ≤ Gstar :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hΓle : Γ ≤ Gstar :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hGstar_nonneg : (0 : ℝ) ≤ Gstar := le_of_lt hGstar_pos
    have hrho_star_le : Gstar ≤ max 1 B0 * Gstar := by
      have h := le_mul_of_one_le_right (a := Gstar) hGstar_nonneg hmax1
      calc Gstar ≤ Gstar * max 1 B0 := h
        _ = max 1 B0 * Gstar := by ring
    have hKneg_pos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ (-s) := Real.rpow_pos_of_pos hKpos _
  
  
  
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hGapp_nonneg : 0 ≤ Gapp := le_of_lt hGapp_pos
  
    have hzero_net : ∀ (L : ℕ), 1 ≤ L → ∃ N : LNN.FNNRep d L,
        N.width ≤ Wapp ∧ N.rho ≤ Gapp ∧ ∀ x ∈ LNN.cube d, N.toFun x = 0 := by
  
      intro L hL
      have hsubz : ∀ (m n : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
          (J : Finset (Fin n)), W = 0 → LNN.FNNRep.subOpNorm W I J = 0 := by
        intro m n W I J hW
        rw [hW]
        simp [LNN.FNNRep.subOpNorm]
      let N : LNN.FNNRep d L :=
        { p := fun l => if l = L + 1 then 1 else d
          hp_pos := by
            intro l hl
            show 1 ≤ (if l = L + 1 then 1 else d)
            split_ifs with h
            · exact le_refl 1
            · exact hd
          hp_zero := by
            show (if 0 = L + 1 then 1 else d) = d
            rw [if_neg (by omega)]
          hp_last := by
            show (if L + 1 = L + 1 then 1 else d) = 1
            rw [if_pos rfl]
          W := fun _ => 0
          b := fun _ => 0 }
      have hne_fam : ∀ l, (N.vertexFam l).Nonempty := by
        intro l
        show (if l = L + 1 then {Finset.univ} else N.vertexFamAux l).Nonempty
        split_ifs with h
        · exact ⟨Finset.univ, Finset.mem_singleton_self _⟩
        · cases l with
          | zero => exact ⟨Finset.univ, Finset.mem_singleton_self _⟩
          | succ k =>
              refine ⟨∅, ?_⟩
              simp [LNN.FNNRep.vertexFamAux, LNN.FNNRep.idxFamily]
      refine ⟨N, ?_, ?_, ?_⟩
      · show (Finset.range (L + 2)).sup N.p ≤ Wapp
        refine Finset.sup_le (fun n hn => ?_)
        have hn2 := Finset.mem_range.mp hn
        have hle : N.p n ≤ d := by
          show (if n = L + 1 then 1 else d) ≤ d
          split_ifs with h
          · omega
          · exact le_refl d
        exact le_trans hle hWapp_d
      · have hlayer0 : ∀ l ∈ Finset.range (L + 1), N.ssnpLayer l = 0 := by
          intro l hl
          obtain ⟨I0, hI0⟩ := hne_fam (l + 1)
          obtain ⟨J0, hJ0⟩ := hne_fam l
          have hz : ∀ b ∈ {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
              r = LNN.FNNRep.subOpNorm (N.W l) I J}, b = 0 := by
            rintro b ⟨I, -, J, -, rfl⟩
            exact hsubz _ _ (N.W l) I J rfl
          have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ I ∈ N.vertexFam (l + 1),
              ∃ J ∈ N.vertexFam l, r = LNN.FNNRep.subOpNorm (N.W l) I J} :=
            ⟨I0, hI0, J0, hJ0, (hsubz _ _ (N.W l) I0 J0 rfl).symm⟩
          show sSup {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
              r = LNN.FNNRep.subOpNorm (N.W l) I J} = 0
          refine le_antisymm ?_ ?_
          · exact Real.sSup_le (fun b hb => by simpa only [hz b hb] using le_refl (0 : ℝ)) le_rfl
          · exact le_csSup ⟨0, fun b hb => by simpa only [hz b hb] using le_refl (0 : ℝ)⟩ hmem
        have hrho : N.rho = 0 := by
          show (∏ l ∈ Finset.range (L + 1), N.ssnpLayer l) = 0
          calc (∏ l ∈ Finset.range (L + 1), N.ssnpLayer l)
              = ∏ l ∈ Finset.range (L + 1), (0 : ℝ) :=
                Finset.prod_congr rfl (fun l hl => hlayer0 l hl)
            _ = 0 := by
                rw [Finset.prod_const, Finset.card_range, pow_succ]
                ring
        rw [hrho]
        exact hGapp_nonneg
      · intro x hx
        have hzero_ev : ∀ k : ℕ,
            LNN.FNNRep.evalAux N (fun i => x (Fin.cast N.hp_zero i)) (k + 1) = fun _ => (0 : ℝ) := by
          intro k
          induction k with
          | zero =>
              funext i
              simp [LNN.FNNRep.evalAux, N]
          | succ k ih =>
              funext i
              simp [LNN.FNNRep.evalAux, N]
        simp only [LNN.FNNRep.toFun]
        rw [hzero_ev L]
  
    by_cases hB0zero : B0 = 0
    · obtain ⟨N, hW, hR, hto⟩ :=
        hzero_net (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) hL1
      refine ⟨N, hW, ?_, ?_⟩
      · simpa only [hB0zero] using le_trans hR hGapp_le_max
      · have hcongr : LNN.supNormOn (LNN.cube d) (fun x => f x - N.toFun x)
            = LNN.supNormOn (LNN.cube d) (fun _ => (0 : ℝ)) :=
          supNormOn_congr _ _ (fun x hx => by
            rw [hzero_of_B0 hB0zero x hx, hto x hx]
            ring)
        rw [hcongr, hzero_sup, hB0zero]
        simp
    · have hB0pos : 0 < B0 := lt_of_le_of_ne hB0 (Ne.symm hB0zero)
      have hg_def : ∀ x : Fin d → ℝ, (fun y : Fin d → ℝ => f y / B0) x * B0 = f x := by
        intro x
        exact div_mul_cancel₀ (f x) (ne_of_gt hB0pos)
      have hdR : (0 : ℝ) < (d : ℝ) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hqJ : Real.logb 2 (D : ℝ) / (d : ℝ) < (J : ℝ) + 1 := by
        have h2 : Real.logb 2 (D : ℝ) / (d : ℝ)
            < ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ : ℤ) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h3 : ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ : ℤ) : ℝ) ≤ (J : ℝ) := by
          have h4 : ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat ≤ J :=
            le_max_right 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat
          have h5 : ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ ≤ (J : ℤ) := by omega
          exact_mod_cast h5
        linarith
  
      have hgscale : (D : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * (2 : ℝ) ^ J := by
        have hx : (0 : ℝ) < (D : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hDposR _
        have hlogid : Real.logb 2 ((D : ℝ) ^ (1 / (d : ℝ)))
            = (1 / (d : ℝ)) * Real.logb 2 (D : ℝ) := by
          simp only [Real.logb, Real.log_rpow hDposR]
          ring
        have hrw : (1 / (d : ℝ)) * Real.logb 2 (D : ℝ)
            = Real.logb 2 (D : ℝ) / (d : ℝ) := by ring
        have hG : Real.logb 2 ((D : ℝ) ^ (1 / (d : ℝ))) ≤ (J : ℝ) + 1 := by
          rw [hlogid, hrw]
          exact le_of_lt hqJ
        have hpow2 : (2 : ℝ) ^ ((J : ℝ) + 1) = 2 * (2 : ℝ) ^ J := by
          rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
            Real.rpow_natCast]
        rw [← hpow2]
        exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx).mp hG
  
      have hDrate : ((2 : ℝ) ^ J) ^ (-s) ≤ (2 : ℝ) ^ s * (D : ℝ) ^ (-(s / (d : ℝ))) := by
        have hP : (0 : ℝ) < (D : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hDposR _
        have h1 : (2 * (2 : ℝ) ^ J) ^ (-s) ≤ ((D : ℝ) ^ (1 / (d : ℝ))) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hP hgscale (by linarith [hs_pos] : -s ≤ 0)
        have h2 : (2 * (2 : ℝ) ^ J) ^ (-s)
            = (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ J) ^ (-s) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hKpos)]
        have h3 : ((D : ℝ) ^ (1 / (d : ℝ))) ^ (-s) = (D : ℝ) ^ (-(s / (d : ℝ))) := by
          rw [← Real.rpow_mul (le_of_lt hDposR)]
          congr 1
          ring
        have h4 : (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ J) ^ (-s)
            ≤ (D : ℝ) ^ (-(s / (d : ℝ))) := by
          rw [← h2, ← h3]
          exact h1
        have h5 : (0 : ℝ) ≤ (2 : ℝ) ^ s :=
          le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s)
        have h6 : (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ J) ^ (-s) * (2 : ℝ) ^ s
            ≤ (D : ℝ) ^ (-(s / (d : ℝ))) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right h4 h5
        have h7 : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel]
          simp
        have h8 : (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ J) ^ (-s) * (2 : ℝ) ^ s
            = ((2 : ℝ) ^ J) ^ (-s) := by
          have hcomm : (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ J) ^ (-s) * (2 : ℝ) ^ s
              = ((2 : ℝ) ^ J) ^ (-s) * ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) := by ring
          rw [hcomm, h7]
          ring
        have h9 : (D : ℝ) ^ (-(s / (d : ℝ))) * (2 : ℝ) ^ s
            = (2 : ℝ) ^ s * (D : ℝ) ^ (-(s / (d : ℝ))) := by ring
        rw [h8, h9] at h6
        exact h6
      have hsup_le : ∀ (g : (Fin d → ℝ) → ℝ) (M : ℝ),
          (∀ x ∈ LNN.cube d, |g x| ≤ M) → LNN.supNormOn (LNN.cube d) g ≤ M := by
        intro g M hM
        show sSup ((fun x => |g x|) '' LNN.cube d) ≤ M
        obtain ⟨x0, hx0⟩ := hcube_ne
        exact csSup_le ⟨_, x0, hx0, rfl⟩ (by rintro b ⟨x, hx, rfl⟩; exact hM x hx)
      have hscale_sup : ∀ (g : (Fin d → ℝ) → ℝ) (M : ℝ),
          (∀ x ∈ LNN.cube d, |g x| ≤ M) →
          LNN.supNormOn (LNN.cube d) (fun x => B0 * g x) ≤ B0 * M := by
        intro g M hM
        refine hsup_le _ _ (fun x hx => ?_)
        calc |B0 * g x| = |g x| * B0 := by
              rw [abs_mul, abs_of_nonneg hB0]
              ring
          _ ≤ M * B0 := mul_le_mul_of_nonneg_right (hM x hx) hB0
          _ = B0 * M := by ring
      have hsup_abs_congr : ∀ (G H : (Fin d → ℝ) → ℝ),
          (∀ x ∈ LNN.cube d, |G x| = |H x|) →
          LNN.supNormOn (LNN.cube d) G = LNN.supNormOn (LNN.cube d) H := by
        intro G H hGH
        have himg : (fun x => |G x|) '' LNN.cube d = (fun x => |H x|) '' LNN.cube d := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, by simp only [hGH x hx]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, by simp only [hGH x hx]⟩
        exact congrArg sSup himg
      have hsup_sub_comm : ∀ (A B : (Fin d → ℝ) → ℝ),
          LNN.supNormOn (LNN.cube d) (fun x => A x - B x)
            = LNN.supNormOn (LNN.cube d) (fun x => B x - A x) := by
        intro A B
        refine hsup_abs_congr _ _ (fun x _ => ?_)
        rw [← neg_sub, abs_neg]
  
  
      have hC5pos : 0 < C₅ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hCqe0 : (0 : ℝ) ≤ Cqe := le_of_lt hCqe
      have hC0_le_C5 : C₀ ≤ C₅ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hNd_le_C5 : (2 : ℝ) ^ (3 * d + 2) *
          ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ)
            ≤ C₅ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have h2d_le_C5 : (2 : ℝ) ^ (d + 2) ≤ C₅ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  
  
  
  
  
      have hC6pos : 0 < C₆ := by
        have hC6eq : C₆ = (m : ℝ) * C₅ := rfl
        rw [hC6eq]
        exact mul_pos (by exact_mod_cast hmp) hC5pos
      have hrate : (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) ≤ C * (D : ℝ) ^ (-(s / (d : ℝ))) := by
        have hsum : (0 : ℝ) ≤ Cqe + C₆ := by linarith [hCqe, hC6pos]
        have h1 : ((2 : ℝ) ^ J) ^ (-s) * (Cqe + C₆)
            ≤ ((2 : ℝ) ^ s * (D : ℝ) ^ (-(s / (d : ℝ)))) * (Cqe + C₆) :=
          mul_le_mul_of_nonneg_right hDrate hsum
        have h2 : ((2 : ℝ) ^ J) ^ (-s) * (Cqe + C₆)
            = (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) := by ring
        have h3 : ((2 : ℝ) ^ s * (D : ℝ) ^ (-(s / (d : ℝ)))) * (Cqe + C₆)
            = ((2 : ℝ) ^ s * (Cqe + C₆)) * (D : ℝ) ^ (-(s / (d : ℝ))) := by ring
        have h4 : ((2 : ℝ) ^ s * (Cqe + C₆)) * (D : ℝ) ^ (-(s / (d : ℝ)))
            ≤ C * (D : ℝ) ^ (-(s / (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_B (le_of_lt (Real.rpow_pos_of_pos hDposR _))
        rw [h2, h3] at h1
        exact le_trans h1 h4
      have herr_tot : ∀ e : ℝ, e ≤ (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) →
          B0 * e ≤ C * B0 * (D : ℝ) ^ (-(s / (d : ℝ))) := by
        intro e he
        have h1 : e * B0 ≤ ((Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s)) * B0 :=
          mul_le_mul_of_nonneg_right he hB0
        have h2 : ((Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s)) * B0
            ≤ (C * (D : ℝ) ^ (-(s / (d : ℝ)))) * B0 :=
          mul_le_mul_of_nonneg_right hrate hB0
        calc B0 * e = e * B0 := by ring
          _ ≤ (C * (D : ℝ) ^ (-(s / (d : ℝ)))) * B0 := le_trans h1 h2
          _ = C * B0 * (D : ℝ) ^ (-(s / (d : ℝ))) := by ring
      have hdiff_ptwise : ∀ (Φ : (Fin d → ℝ) → ℝ)
          (N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
          (∀ x : Fin d → ℝ, N.toFun x = B0 * Φ x) →
          ∀ x ∈ LNN.cube d,
            f x - N.toFun x = B0 * ((fun y : Fin d → ℝ => f y / B0 - Φ y) x) := by
        intro Φ N hN x _
        have h2 : f x / B0 * B0 = f x := hg_def x
        have key : f x - B0 * Φ x = B0 * (f x / B0 - Φ x) := by
          conv_lhs => rw [← h2]
          ring
        rw [hN x]
        exact key
      have hfinal_sup : ∀ (Φ : (Fin d → ℝ) → ℝ)
          (N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
          (∀ x : Fin d → ℝ, N.toFun x = B0 * Φ x) →
          (∀ x ∈ LNN.cube d, |(fun y : Fin d → ℝ => f y / B0 - Φ y) x|
            ≤ (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s)) →
          LNN.supNormOn (LNN.cube d) (fun x => f x - N.toFun x)
            ≤ C * B0 * (D : ℝ) ^ (-(s / (d : ℝ))) := by
        intro Φ N hN hK
        have heq : LNN.supNormOn (LNN.cube d) (fun x => f x - N.toFun x)
            = LNN.supNormOn (LNN.cube d)
                (fun x => B0 * ((fun y : Fin d → ℝ => f y / B0 - Φ y) x)) :=
          supNormOn_congr _ _ (hdiff_ptwise Φ N hN)
        rw [heq]
        refine le_trans (hscale_sup _ _ hK) ?_
        exact herr_tot _ (le_refl _)
  
  
  
  
  
  
  
  
  
  
  
  
  
  
      have hlogb2D_nonneg : (0 : ℝ) ≤ Real.logb 2 (D : ℝ) :=
        (Real.le_logb_iff_rpow_le (b := 2) (x := (0 : ℝ)) (y := (D : ℝ))
          (by norm_num) hDposR).mpr (by
            have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
            simpa using h1)
      have hF0 : (0 : ℤ) ≤ ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ :=
        Int.le_floor.mpr (by
          push_cast
          exact div_nonneg hlogb2D_nonneg (le_of_lt hdR))
      have hKd_le : ((2 : ℝ) ^ J) ^ d ≤ (2 : ℝ) ^ d * (D : ℝ) := by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        by_cases hJ : J = 1
        · rw [hJ, pow_one]
          have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
          simpa using mul_le_mul_of_nonneg_left hD1 hpow
        · have h2 : 1 < ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat := by
            rcases lt_or_ge 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat with h | h
            · exact h
            · have h5 : J = 1 := by
                rw [show J = max 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat from rfl,
                  max_eq_left h]
              exact absurd h5 hJ
          have hJF : J = ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat := by
            rw [show J = max 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat from rfl]
            exact max_eq_right (le_of_lt h2)
          have hcast : ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat : ℕ) : ℝ)
              = ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ : ℤ) : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hF0)
          have hjd : (J : ℝ) * (d : ℝ) ≤ Real.logb 2 (D : ℝ) := by
            rw [hJF, hcast]
            have h6 := mul_le_mul_of_nonneg_right
              (Int.floor_le (Real.logb 2 (D : ℝ) / (d : ℝ))) (le_of_lt hdR)
            rwa [div_mul_cancel₀ _ (ne_of_gt hdR)] at h6
          have hexp : ((2 : ℝ) ^ J) ^ d = (2 : ℝ) ^ ((J : ℝ) * (d : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ J) d, ← Real.rpow_natCast (2 : ℝ) J,
              ← Real.rpow_mul (x := 2) (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hexp]
          have hmain : (2 : ℝ) ^ ((J : ℝ) * (d : ℝ)) ≤ (D : ℝ) :=
            (Real.le_logb_iff_rpow_le (b := 2) (x := (J : ℝ) * (d : ℝ)) (y := (D : ℝ))
              (by norm_num) hDposR).mp hjd
          have h9 : (D : ℝ) ≤ (2 : ℝ) ^ d * (D : ℝ) := by
            have h10 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            simpa using mul_le_mul_of_nonneg_right h10 (le_of_lt hDposR)
          linarith [hmain, h9]
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 * (D : ℝ)) := by
        have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        refine (Real.le_logb_iff_rpow_le (b := 2) (x := (1 : ℝ)) (y := 2 * (D : ℝ))
          (by norm_num) (by linarith : (0 : ℝ) < 2 * (D : ℝ))).mpr ?_
        rw [Real.rpow_one]
        linarith
  
      have hAd_ge_one : (1 : ℝ) ≤ Ad := le_trans hA₀ (le_max_left _ _)
      have hAd_le_C₃ : Ad ≤ C₃ :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
      have hA₂_le_C₃ : A₂ ≤ C₃ :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      have hcd_pos : 0 < cd := lt_min hc₀ hc₁
  
  
  
  
      have hAKd : ∀ A : ℝ, A ≤ C₃ → 0 ≤ A → A * ((2 : ℝ) ^ J) ^ d ≤
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) := by
        intro A hA hA0
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hC₃0 : (0 : ℝ) ≤ C₃ := le_trans zero_le_one (le_trans hAd_ge_one hAd_le_C₃)
        have h1 : A * ((2 : ℝ) ^ J) ^ d ≤ C₃ * ((2 : ℝ) ^ J) ^ d :=
          mul_le_mul_of_nonneg_right hA (by positivity)
        have h2 : C₃ * ((2 : ℝ) ^ J) ^ d ≤ C₃ * ((2 : ℝ) ^ d * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hKd_le hC₃0
        have h2d : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) := by
          rw [pow_succ]
          have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
          linarith
        have h3 : C₃ * ((2 : ℝ) ^ d * (D : ℝ)) ≤ (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) := by
          have h3a : C₃ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) * C₃ := by
            calc C₃ * (2 : ℝ) ^ d ≤ C₃ * (2 : ℝ) ^ (d + 1) :=
                mul_le_mul_of_nonneg_left h2d hC₃0
              _ = (2 : ℝ) ^ (d + 1) * C₃ := by ring
          calc C₃ * ((2 : ℝ) ^ d * (D : ℝ)) = (C₃ * (2 : ℝ) ^ d) * (D : ℝ) := by ring
            _ ≤ ((2 : ℝ) ^ (d + 1) * C₃) * (D : ℝ) :=
                mul_le_mul_of_nonneg_right h3a (by linarith)
            _ = (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) := by ring
        have h4 : (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) ≤ C * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hC_A (by linarith)
        have h5 : C * (D : ℝ) ≤ C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
          have h0 : (0 : ℝ) ≤ C * (D : ℝ) := le_of_lt (mul_pos hC_pos hDposR)
          calc C * (D : ℝ) = C * (D : ℝ) * 1 := (mul_one _).symm
            _ ≤ C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog1 h0
        have h6 : C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))
            ≤ (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) := Nat.le_ceil _
        linarith [h1, h2, h3, h4, h5, h6]
      have hA₂_Kd_le : A₂ * ((2 : ℝ) ^ J) ^ d ≤
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) :=
        hAKd A₂ hA₂_le_C₃ (le_trans zero_le_one hA₂)
      have hA₀_Kd_le : A₀ * ((2 : ℝ) ^ J) ^ d ≤
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) :=
        hAKd A₀ (le_trans (le_max_left _ _) hAd_le_C₃) (le_trans zero_le_one hA₀)
      have hA₁_Kd_le : A₁ * ((2 : ℝ) ^ J) ^ d ≤
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) :=
        hAKd A₁ (le_trans (le_max_right _ _) hAd_le_C₃) (le_trans zero_le_one hA₁)
      obtain ⟨hγclass, hgrid_eq⟩ :=
        statopia_math_node_2065202925_8f83fef0 d hd s hs B0 hB0pos f hf J hJ1
      have hcls₀ :
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.holderClass d s 1
            (fun z : Fin d → ℝ => f z / B0) :=
        statopia_math_node_2926205744_38ed9f9d d hd s hs B0 hB0pos f hf
      have hcls₁ :
          PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.HolderClass
            d s 1 (fun z : Fin d → ℝ => f z / B0) :=
        statopia_math_node_1471522386_b0c03490 d hd s hs B0 hB0pos f hf
      have hcls₂ :
          PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.HolderClass
            d s (Nat.ceil s - 1) 1 (fun z : Fin d → ℝ => f z / B0) :=
        statopia_math_node_559750428_58782c4a d hd s hs B0 hB0pos f hf
      have hcompact_cube : IsCompact (LNN.cube d) := by
        rw [hcube_Icc]
        exact isCompact_Icc
      have hcontOn_γ : ContinuousOn (fun z : Fin d → ℝ => f z / B0) (LNN.cube d) := by
        have h := hf
        simp only [LNN.holderClass] at h
        intro y hy
        exact ((h.1 y hy).continuousWithinAt).div continuousWithinAt_const (ne_of_gt hB0pos)
      have hT_K := H2 1 (by norm_num) (fun z : Fin d → ℝ => f z / B0) hγclass J hJ1
      have hlog2K_le : Real.logb 2 (2 * (2 : ℝ) ^ J) ≤ (J : ℝ) + 1 := by
        refine (Real.logb_le_iff_le_rpow (b := 2) (x := 2 * (2 : ℝ) ^ J) (y := (J : ℝ) + 1)
          (by norm_num) (by positivity)).mpr ?_
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
        linarith
      have hbdd_diff : ∀ G : (Fin d → ℝ) → ℝ, Continuous G →
          BddAbove ((fun x => |f x / B0 - G x|) '' LNN.cube d) := by
        intro G hG
        exact hcompact_cube.bddAbove_image (hcontOn_γ.sub hG.continuousOn).abs
      have hbdd_div : ∀ (L : ℕ), 1 ≤ L → ∀ (Ψ : (Fin d → ℝ) → ℝ) (M : LNN.FNNRep d L),
          Continuous Ψ → BddAbove ((fun x => |Ψ x - M.toFun x / B0|) '' LNN.cube d) := by
        intro L hL Ψ M hΨ
        have hM : Continuous M.toFun := (statopia_math_node_455068340_5900511c d L hd hL M).1
        exact hcompact_cube.bddAbove_image (hΨ.sub (hM.div_const B0)).continuousOn.abs
      have hW₂1 : 1 ≤ W₂ := hW₂
      have hnethigh : ∀ (α : Fin d → ℕ), d + 1 ≤ ∑ j, α j → ∑ j, α j ≤ u →
          ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
              LNN.supNormOn (LNN.cube d)
                (fun x => N.toFun x -
                  PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                    (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) ≤
                (2 : ℝ) ^ (d + 2) *
                  (((2 : ℝ) ^ J) ^
                    (-(PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum α : ℤ))) *
                  (2 : ℝ) ^ (-(c₂ * (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) /
                    ((2 : ℝ) ^ J) ^ d)) := by
        intro α hα1 hα2
        obtain ⟨Phi, hPhi, hpoint⟩ :=
          H5 J (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ1) (fun z : Fin d → ℝ => f z / B0)
            hcls₂ α hα1 hα2 (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))
            hA₂_Kd_le
        obtain ⟨N, -, hNW, hNR, hpt, -⟩ :=
          statopia_math_node_2670378161_c7c7ec9e d hd s hs
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) W₂ hL1 hW₂1 Γ hΓ Phi hPhi
        refine ⟨N, le_trans hNW hW2le, le_trans hNR hΓle, ?_⟩
        refine hsup_le _ _ (fun x hx => ?_)
        exact hpt _ _ (fun y hy => hpoint y (hcube_Icc ▸ hy)) x hx
  
  
      have hscale_net : ∀ (L : ℕ), 1 ≤ L → ∀ N : LNN.FNNRep d L,
          N.width ≤ Wstar → N.rho ≤ Gstar →
          ∃ M : LNN.FNNRep d L,
            (∀ x : Fin d → ℝ, M.toFun x = B0 * N.toFun x) ∧
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar := by
        intro L hL N hNW hNR
        obtain ⟨M, hMto, hMW, -, hMr⟩ :=
          statopia_math_node_1693812984_9fa0eba1 d L hd hL N B0 hB0
        refine ⟨M, hMto, ?_, le_trans hMr
          (mul_le_mul_of_nonneg_left hNR (le_trans zero_le_one (le_max_left 1 B0)))⟩
        rw [hMW]
        exact hNW
  
      obtain ⟨hcontΨ₀, hcontΨr, hcontΨα⟩ :=
        statopia_math_node_3550976420_9c99fdda d (2 ^ J) (fun z : Fin d → ℝ => f z / B0)
      have hcont_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → (Fin d → ℝ) → ℝ),
          (∀ i ∈ s, Continuous (F i)) → Continuous (fun x => ∑ i ∈ s, F i x) := by
        intro ι s F hF
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
            have h1 : Continuous (fun x => F a x + ∑ i ∈ s, F i x) :=
              (hF a (Finset.mem_insert_self a s)).add
                (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
            simpa [Finset.sum_insert ha] using h1
      have hcont_r : Continuous (fun x : Fin d → ℝ =>
          ∑ r ∈ Finset.Icc 1 (min u d),
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
              r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) :=
        hcont_sum (Finset.Icc 1 (min u d))
          (fun r x => PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
            r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) (fun r _ => hcontΨr r)
      have hcont_high : Continuous (fun x : Fin d → ℝ =>
          ∑ α ∈ high,
            PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
              (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) :=
        hcont_sum high
          (fun α x => PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
            (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) (fun α _ => hcontΨα α)
      have hcont_grid : Continuous (fun x : Fin d → ℝ =>
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x
            + (∑ r ∈ Finset.Icc 1 (min u d),
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)
            + (∑ α ∈ high,
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x)) :=
        (hcontΨ₀.add hcont_r).add hcont_high
  
  
      have hK_le_2D : (2 : ℝ) ^ J ≤ 2 * (D : ℝ) := by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        rcases eq_or_lt_of_le hJ1 with hJ | hJ
        · rw [← hJ, pow_one]
          linarith
        · have h2 : 1 < ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat := by
            rcases lt_or_ge 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat with h | h
            · exact h
            · have h5 : J = 1 := by
                rw [show J = max 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat from rfl,
                  max_eq_left h]
              omega
          have hJF : J = ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat := by
            rw [show J = max 1 ⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat from rfl]
            exact max_eq_right (le_of_lt h2)
          have hcast : ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋.toNat : ℕ) : ℝ)
              = ((⌊Real.logb 2 (D : ℝ) / (d : ℝ)⌋ : ℤ) : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hF0)
          have hjd : (J : ℝ) * (d : ℝ) ≤ Real.logb 2 (D : ℝ) := by
            rw [hJF, hcast]
            have h6 := mul_le_mul_of_nonneg_right
              (Int.floor_le (Real.logb 2 (D : ℝ) / (d : ℝ))) (le_of_lt hdR)
            rwa [div_mul_cancel₀ _ (ne_of_gt hdR)] at h6
          have hmain : (2 : ℝ) ^ ((J : ℝ) * (d : ℝ)) ≤ (D : ℝ) :=
            (Real.le_logb_iff_rpow_le (b := 2) (x := (J : ℝ) * (d : ℝ)) (y := (D : ℝ))
              (by norm_num) hDposR).mp hjd
          have hmono : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ ((J : ℝ) * (d : ℝ)) := by
            rw [show (2 : ℝ) ^ J = (2 : ℝ) ^ ((J : ℝ)) from by rw [Real.rpow_natCast]]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
            have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have hJnn : (0 : ℝ) ≤ (J : ℝ) := by positivity
            calc (J : ℝ) = (J : ℝ) * 1 := (mul_one _).symm
              _ ≤ (J : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1' hJnn
          linarith [hmono, hmain, hD1]
      have hlogJ : (J : ℝ) ≤ Real.logb 2 (2 * (D : ℝ)) := by
        refine (Real.le_logb_iff_rpow_le (b := 2) (x := (J : ℝ)) (y := 2 * (D : ℝ))
          (by norm_num) (by linarith)).mpr ?_
        rw [Real.rpow_natCast]
        exact hK_le_2D
      have hJlog : (J : ℝ) + 1 ≤ 2 * Real.logb 2 (2 * (D : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith
      have hKrpow : ((2 : ℝ) ^ J) ^ (-s) = (2 : ℝ) ^ (-(s * (J : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) J,
          ← Real.rpow_mul (x := 2) (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      have hrpow_mono_neg : ∀ A B : ℝ, A ≤ B → (2 : ℝ) ^ (-B) ≤ (2 : ℝ) ^ (-A) := by
        intro A B hAB
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      have hlogK0 : (0 : ℝ) ≤ Real.logb 2 (2 * (2 : ℝ) ^ J) := by
        refine (Real.le_logb_iff_rpow_le (b := 2) (x := (0 : ℝ)) (y := 2 * (2 : ℝ) ^ J)
          (by norm_num) (by positivity)).mpr ?_
        rw [Real.rpow_zero]
        linarith [hK1]
      have hrpow_gate : ∀ x : ℝ, s * (J : ℝ) ≤ x → (2 : ℝ) ^ (-x) ≤ ((2 : ℝ) ^ J) ^ (-s) := by
        intro x hx
        rw [hKrpow]
        exact hrpow_mono_neg _ _ hx
      have hden1_pos : (0 : ℝ) < ((J : ℝ) + 1) ^ d := by positivity
      have hmul_log : C₃ * ((2 : ℝ) ^ J) ^ d * Real.logb 2 (2 * (2 : ℝ) ^ J)
          ≤ (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
        have hC₃0 : (0 : ℝ) ≤ C₃ := le_trans zero_le_one (le_trans hAd_ge_one hAd_le_C₃)
        have h1 : C₃ * ((2 : ℝ) ^ J) ^ d * Real.logb 2 (2 * (2 : ℝ) ^ J)
            ≤ C₃ * ((2 : ℝ) ^ d * (D : ℝ)) * ((J : ℝ) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKd_le hC₃0) hlog2K_le hlogK0
            (mul_nonneg hC₃0 (by positivity))
        have h2 : C₃ * ((2 : ℝ) ^ d * (D : ℝ)) * ((J : ℝ) + 1)
            ≤ C₃ * ((2 : ℝ) ^ d * (D : ℝ)) * (2 * Real.logb 2 (2 * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hJlog (mul_nonneg hC₃0 (by positivity))
        have h3 : C₃ * ((2 : ℝ) ^ d * (D : ℝ)) * (2 * Real.logb 2 (2 * (D : ℝ)))
            = (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
          rw [show (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ d * 2 by rw [pow_succ]]
          ring
        exact le_trans h1 (le_trans h2 (le_of_eq h3))
      have hκ₅0 : (0 : ℝ) ≤ κ₅ := le_max_left 0 _
      have hκ₆0 : (0 : ℝ) ≤ κ₆ := le_max_left 0 _
      have hbig : C₃ * ((2 : ℝ) ^ J) ^ d * Real.logb 2 (2 * (2 : ℝ) ^ J)
          ≤ C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
        have h0 : (0 : ℝ) ≤ (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) :=
          mul_nonneg (le_of_lt hDposR) (le_of_lt hlog)
        have h1 : (2 : ℝ) ^ (d + 1) * C₃ * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))
            = ((2 : ℝ) ^ (d + 1) * C₃) * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ))) := by
          ring
        have h2 : ((2 : ℝ) ^ (d + 1) * C₃) * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ)))
            ≤ C * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_A h0
        have h3 : C * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ)))
            = C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by ring
        exact le_trans hmul_log (le_trans (le_of_eq h1) (le_trans h2 (le_of_eq h3)))
      have hLK_le :
          Nat.ceil (C₃ * ((2 ^ J : ℕ) : ℝ) ^ d * Real.logb 2 (2 * ((2 ^ J : ℕ) : ℝ)))
            ≤ Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) := by
        have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
        rw [hcast]
        exact Nat.ceil_mono hbig
      obtain ⟨hLK_Ad, hLK_A₂, hLK_s, hLK_r, hLK_high⟩ :=
        statopia_math_node_691698061_ff3eefcf d hd s hs Ad A₂ cd c₂ κ₅ κ₆ C₃
          hAd_ge_one hA₂ hcd_pos hc₂ hκ₅0 hκ₆0 (le_refl C₃) J hJ1
      have hdiv_le : ∀ (A B den : ℝ), 0 < den → A ≤ B → A / den ≤ B / den := by
        intro A B den hden hAB
        have h0 : (0 : ℝ) ≤ (B - A) / den := div_nonneg (by linarith) (le_of_lt hden)
        have h1 : (B - A) / den = B / den - A / den := sub_div B A den
        linarith [h0, h1]
      have hinv_le_one : ∀ r : ℕ, (((2 : ℝ) ^ J) ^ r)⁻¹ ≤ 1 := by
        intro r
        have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ J) ^ r := one_le_pow₀ hK1
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ r := lt_of_lt_of_le zero_lt_one h1
        have hinv : (0 : ℝ) ≤ (((2 : ℝ) ^ J) ^ r)⁻¹ := le_of_lt (inv_pos.mpr hpos)
        have h := mul_le_mul_of_nonneg_left h1 hinv
        rwa [mul_one, inv_mul_cancel₀ (ne_of_gt hpos)] at h
      have hden2_pos : (0 : ℝ) < ((J : ℝ) + 2) ^ (d - 1) := by positivity
      have hKd_pos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ d := by positivity
      have hLKleR : ((Nat.ceil (C₃ * ((2 ^ J : ℕ) : ℝ) ^ d *
          Real.logb 2 (2 * ((2 ^ J : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) := by
        exact_mod_cast hLK_le
      have hexp₀ : s * (J : ℝ) ≤
          c₀ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) /
            ((J : ℝ) + 1) ^ d := by
        have hnum : cd * ((Nat.ceil (C₃ * ((2 ^ J : ℕ) : ℝ) ^ d *
            Real.logb 2 (2 * ((2 ^ J : ℕ) : ℝ))) : ℕ) : ℝ)
            ≤ c₀ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hLKleR (le_of_lt hc₀))
        exact le_trans hLK_s (hdiv_le _ _ _ hden1_pos hnum)
      have hexp_r : s * (J : ℝ) + κ₅ ≤
          c₁ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) /
            ((J : ℝ) + 2) ^ (d - 1) := by
        have hnum : cd * ((Nat.ceil (C₃ * ((2 ^ J : ℕ) : ℝ) ^ d *
            Real.logb 2 (2 * ((2 ^ J : ℕ) : ℝ))) : ℕ) : ℝ)
            ≤ c₁ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hLKleR (le_of_lt hc₁))
        exact le_trans hLK_r (hdiv_le _ _ _ hden2_pos hnum)
      have hcast_base : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
      have hcastd : (((2 ^ J : ℕ) : ℝ)) ^ d = ((2 : ℝ) ^ J) ^ d := by rw [hcast_base]
      have hcastd_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) ^ d := by
        rw [hcastd]; exact hKd_pos
      have hexp_high' : s * (J : ℝ) + κ₆ ≤
          c₂ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) /
            ((2 ^ J : ℕ) : ℝ) ^ d :=
        le_trans hLK_high (hdiv_le _ _ _ hcastd_pos
          (mul_le_mul_of_nonneg_left hLKleR (le_of_lt hc₂)))
      have hexp_high : s * (J : ℝ) + κ₆ ≤
          c₂ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ) /
            ((2 : ℝ) ^ J) ^ d := by
        rw [hcastd] at hexp_high'
        exact hexp_high'
  
      have hconv₀ : C₀ * Real.rpow 2
          (-(c₀ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ)) /
            ((J : ℝ) + 1) ^ d) ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        have hgate : Real.rpow 2
            (-(c₀ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ)) /
              ((J : ℝ) + 1) ^ d) ≤ ((2 : ℝ) ^ J) ^ (-s) := by
          rw [neg_div]
          exact hrpow_gate _ hexp₀
        have h0 : (0 : ℝ) ≤ Real.rpow 2
            (-(c₀ * ((Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℕ) : ℝ)) /
              ((J : ℝ) + 1) ^ d) := Real.rpow_nonneg (by norm_num) _
        exact le_trans (mul_le_mul_of_nonneg_right hC0_le_C5 h0)
          (mul_le_mul_of_nonneg_left hgate (le_of_lt hC5pos))
      have hgate_r : (2 : ℝ) ^
          (-(c₁ * ↑(Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) /
            ((J : ℝ) + 2) ^ (d - 1))) ≤ ((2 : ℝ) ^ J) ^ (-s) :=
        hrpow_gate _ (by linarith [hexp_r, hκ₅0])
      have hconv_r : ∀ r : ℕ, (2 : ℝ) ^ (3 * d + 2) *
          ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ) *
          (((2 : ℝ) ^ J) ^ r)⁻¹ *
          (2 : ℝ) ^ (-(c₁ * ↑(Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) /
            (((J : ℝ) + 2) ^ (d - 1)))) ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro r
        have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * d + 2) *
            ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ) :=
          mul_nonneg (by positivity) (Nat.cast_nonneg _)
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * d + 2) *
            ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ) *
            (((2 : ℝ) ^ J) ^ r)⁻¹ :=
          mul_nonneg hXnn (by positivity)
        refine le_trans (mul_le_mul_of_nonneg_left hgate_r hnn) ?_
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hinv_le_one r) hXnn) (le_of_lt hKneg_pos)) ?_
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hKneg_pos)
        rw [mul_one]
        exact hNd_le_C5
      have hKzpow : ∀ n : ℕ, (((2 : ℝ) ^ J) ^ (-(n : ℤ))) ≤ 1 := by
        intro n
        have h : (((2 : ℝ) ^ J) ^ (-(n : ℤ))) = ((((2 : ℝ) ^ J) ^ n))⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        rw [h]
        exact hinv_le_one n
      have hgate_high : (2 : ℝ) ^
          (-(c₂ * ↑(Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) /
            ((2 : ℝ) ^ J) ^ d)) ≤ ((2 : ℝ) ^ J) ^ (-s) :=
        hrpow_gate _ (by linarith [hexp_high, hκ₆0])
      have hconv_high : ∀ n : ℕ, (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ J) ^ (-(n : ℤ))) *
          (2 : ℝ) ^ (-(c₂ * ↑(Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) /
            ((2 : ℝ) ^ J) ^ d)) ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro n
        have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by positivity
        have hXinv : (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ J) ^ (-(n : ℤ))) ≤ (2 : ℝ) ^ (d + 2) := by
          calc (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ J) ^ (-(n : ℤ)))
              ≤ (2 : ℝ) ^ (d + 2) * 1 := mul_le_mul_of_nonneg_left (hKzpow n) hXnn
            _ = (2 : ℝ) ^ (d + 2) := mul_one _
        have h1 : (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ J) ^ (-(n : ℤ))) *
            (2 : ℝ) ^ (-(c₂ * ↑(Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) /
              ((2 : ℝ) ^ J) ^ d))
            ≤ (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ J) ^ (-s) :=
          mul_le_mul hXinv hgate_high (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hXnn
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2d_le_C5 (le_of_lt hKneg_pos))
      have hpiece : ∀ (Ψ : (Fin d → ℝ) → ℝ)
          (N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
          N.width ≤ Wstar → N.rho ≤ Gstar →
          LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - Ψ x)
            ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) →
          ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x => Ψ x - M.toFun x / B0)
                ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro Ψ N hNW hNR herr
        obtain ⟨M, hMto, hMW, hMr⟩ := hscale_net _ hL1 N hNW hNR
        have hdiv : ∀ x : Fin d → ℝ, M.toFun x / B0 = N.toFun x := fun x => by
          rw [hMto x, div_eq_mul_inv, mul_comm (B0 * N.toFun x) B0⁻¹, ← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hB0pos), one_mul]
        refine ⟨M, hMW, hMr, ?_⟩
        have hc : LNN.supNormOn (LNN.cube d) (fun x => Ψ x - M.toFun x / B0)
            = LNN.supNormOn (LNN.cube d) (fun x => Ψ x - N.toFun x) :=
          supNormOn_congr _ _ (fun x _ => by
            show Ψ x - M.toFun x / B0 = Ψ x - N.toFun x
            rw [hdiv x])
        have hs : LNN.supNormOn (LNN.cube d) (fun x => Ψ x - N.toFun x)
            = LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - Ψ x) :=
          hsup_sub_comm (fun x => Ψ x) (fun x => N.toFun x)
        rw [hc, hs]
        exact herr
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
      have hnet₀ : ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
          N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
            LNN.supNormOn (LNN.cube d)
              (fun x => N.toFun x -
                PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
                  d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) ≤
              C₀ * Real.rpow 2
                (-(c₀ * (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ)) /
                  ((J : ℝ) + 1) ^ d) := by
        obtain ⟨M₀, hM₀W, hM₀R, hM₀e⟩ :=
          H3' J hJ1 (fun z : Fin d → ℝ => f z / B0) hcls₀
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) hA₀_Kd_le
        obtain ⟨N, -, hNW, hNR, hsupid, -⟩ :=
          statopia_math_node_1988092689_ad37e172 d
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) hd hL1 M₀
        refine ⟨N, le_trans hNW (le_trans hM₀W hW0le),
          le_trans hNR (le_trans hM₀R hG0le), ?_⟩
        rw [hsupid (fun x => PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0 d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)]
        exact hM₀e
  
      have hnetr : ∀ (r : ℕ), 1 ≤ r → r ≤ min u d →
          ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
              LNN.supNormOn (LNN.cube d)
                (fun x => N.toFun x -
                  PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                    r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) ≤
                (2 : ℝ) ^ (3 * d + 2) *
                  ((PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Nd d : ℕ) : ℝ) *
                  (((2 : ℝ) ^ J) ^ r)⁻¹ *
                  (2 : ℝ) ^ (-(c₁ * (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) : ℝ) /
                    (((J : ℝ) + 2) ^ (d - 1)))) := by
        intro r hr1 hr2
        obtain ⟨Phi, hPhi, herr⟩ :=
          H4 J hJ1 (fun z : Fin d → ℝ => f z / B0) hcls₁ r hr1
            (le_trans hr2 (le_of_eq (min_comm u d)))
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) hA₁_Kd_le
        obtain ⟨N, -, hNW, hNR, hsupid⟩ :=
          statopia_math_node_2876950145_8d2fba33 d hd s hs
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) hL1 Phi hPhi
        refine ⟨N, le_trans hNW hWdle, le_trans hNR hGdsle, ?_⟩
        rw [hsupid (fun x =>
          PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
            r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)]
        have hset : ((fun x => |Phi x -
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
              r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x|) ''
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.unitCube d) =
            {t : ℝ | ∃ x ∈ PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.unitCube d,
              t = |Phi x -
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x|} := by
          ext t
          rw [Set.mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
        rw [hset]
        exact herr
      have hT_K' := hT_K
      simp only [mul_one] at hT_K'
      have hcv₀ : ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
          N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
            LNN.supNormOn (LNN.cube d) (fun x => N.toFun x -
              PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
                d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) ≤
              C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        obtain ⟨N, h1, h2, h3⟩ := hnet₀
        exact ⟨N, h1, h2, le_trans h3 hconv₀⟩
      have hcvr : ∀ (r : ℕ), 1 ≤ r → r ≤ min u d →
          ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x => N.toFun x -
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro r hr1 hr2
        obtain ⟨N, h1, h2, h3⟩ := hnetr r hr1 hr2
        exact ⟨N, h1, h2, le_trans h3 (hconv_r r)⟩
      have hcvhigh : ∀ (α : Fin d → ℕ), d + 1 ≤ ∑ j, α j → ∑ j, α j ≤ u →
          ∃ N : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            N.width ≤ Wstar ∧ N.rho ≤ Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x => N.toFun x -
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro α hα1 hα2
        obtain ⟨N, h1, h2, h3⟩ := hnethigh α hα1 hα2
        exact ⟨N, h1, h2, le_trans h3 (hconv_high
          (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum α))⟩
      have hpiece₀ : ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
          M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
            LNN.supNormOn (LNN.cube d) (fun x =>
              PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
                d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x - M.toFun x / B0) ≤
              C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        obtain ⟨N, h1, h2, h3⟩ := hcv₀
        obtain ⟨M, hMW, hMR, hMerr⟩ :=
          hpiece (fun x =>
            PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) N h1 h2 h3
        exact ⟨M, hMW, hMR, hMerr⟩
      have hpiecer : ∀ (r : ℕ), 1 ≤ r → r ≤ min u d →
          ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x =>
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x - M.toFun x / B0) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro r hr1 hr2
        obtain ⟨N, h1, h2, h3⟩ := hcvr r hr1 hr2
        obtain ⟨M, hMW, hMR, hMerr⟩ :=
          hpiece (fun x =>
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
              r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) N h1 h2 h3
        exact ⟨M, hMW, hMR, hMerr⟩
      have hpiecehigh : ∀ (α : Fin d → ℕ), d + 1 ≤ ∑ j, α j → ∑ j, α j ≤ u →
          ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x =>
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x - M.toFun x / B0) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro α hα1 hα2
        obtain ⟨N, h1, h2, h3⟩ := hcvhigh α hα1 hα2
        obtain ⟨M, hMW, hMR, hMerr⟩ :=
          hpiece (fun x =>
            PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
              (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) N h1 h2 h3
        exact ⟨M, hMW, hMR, hMerr⟩
      have hbdd_grid := hbdd_diff _ hcont_grid
      have hCj3 : ∀ (T : (Fin d → ℝ) → ℝ),
          LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - T x)
              ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) →
            ∀ (S : (Fin d → ℝ) → ℝ), (∀ x ∈ LNN.cube d, S x = T x) →
              LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - S x)
                ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) := by
        intro T hT S hST
        rw [supNormOn_congr (fun x => f x / B0 - S x) (fun x => f x / B0 - T x)
          (fun x hx => by
            show f x / B0 - S x = f x / B0 - T x
            rw [hST x hx])]
        exact hT
      have hCj5 : ∀ (T : (Fin d → ℝ) → ℝ),
          BddAbove ((fun x => |f x / B0 - T x|) '' LNN.cube d) →
            ∀ (S : (Fin d → ℝ) → ℝ), (∀ x ∈ LNN.cube d, S x = T x) →
              BddAbove ((fun x => |f x / B0 - S x|) '' LNN.cube d) := by
        intro T hT S hST
        refine (hbdd_congr (fun x => f x / B0 - S x) (fun x => f x / B0 - T x)
          (fun x hx => ?_)).mpr hT
        show f x / B0 - S x = f x / B0 - T x
        rw [hST x hx]
      let G3 : (Fin d → ℝ) → ℝ := fun x =>
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
            d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x
          + (∑ r ∈ Finset.Icc 1 (min u d),
              PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)
          + (∑ α ∈ high,
              PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x)
      have hG3_cont : Continuous G3 := hcont_grid
      have hG3_bdd : BddAbove ((fun x => |f x / B0 - G3 x|) '' LNN.cube d) :=
        hbdd_diff G3 hG3_cont
      have hG3_bound : LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - G3 x)
          ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) :=
        hCj3 _ hT_K' G3 (fun x hx => (hgrid_eq x hx).symm)
      have hHighCard : Fintype.card ↥high = high.card := Fintype.card_coe high
  
      have hIccCard : Fintype.card ↥(Finset.Icc 1 (min u d)) = min u d := by
        have e : ↥(Finset.Icc 1 (min u d)) ≃ Fin (min u d) :=
          { toFun := fun i => ⟨i.1 - 1, by
              obtain ⟨-, h2⟩ := Finset.mem_Icc.mp i.2
              omega⟩
            invFun := fun k => ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            left_inv := by
              intro i
              apply Subtype.ext
              obtain ⟨h1, -⟩ := Finset.mem_Icc.mp i.2
              show i.1 - 1 + 1 = i.1
              omega
            right_inv := by
              intro k
              apply Fin.ext
              show k.1 + 1 - 1 = k.1
              omega }
        rw [Fintype.card_congr e, Fintype.card_fin]
      have hcardBlocks :
          Fintype.card (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high) = m := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hIccCard,
          Fintype.card_coe]
        show (1 : ℕ) + (min u d + high.card) = 1 + min u d + high.card
        omega
  
      let eB : Fin m ≃ (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high) :=
        (finCongr hcardBlocks).symm.trans
          (Fintype.equivFin (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high)).symm
      obtain ⟨M₀, hM₀W, hM₀R, hM₀e⟩ := hpiece₀
      have hMid : ∀ i : ↥(Finset.Icc 1 (min u d)),
          ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x =>
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  ↑i (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x - M.toFun x / B0) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro i
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp i.2
        exact hpiecer ↑i h1 h2
      have hHighW : ∀ α : ↥high,
          ∃ M : LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))),
            M.width ≤ Wstar ∧ M.rho ≤ max 1 B0 * Gstar ∧
              LNN.supNormOn (LNN.cube d) (fun x =>
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) ↑α x - M.toFun x / B0) ≤
                C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro α
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp α.2
        exact hpiecehigh ↑α h1 h2
      let Ψb : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high) → (Fin d → ℝ) → ℝ :=
        fun b => match b with
          | Sum.inl _ => fun x =>
              PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
                d (2 ^ J) (fun z => f z / B0) x
          | Sum.inr (Sum.inl i) => fun x =>
              PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                ↑i (2 ^ J) (fun z => f z / B0) x
          | Sum.inr (Sum.inr α) => fun x =>
              PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                (2 ^ J) (fun z => f z / B0) ↑α x
      let NsB : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high) →
          LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) :=
        fun b => match b with
          | Sum.inl _ => M₀
          | Sum.inr (Sum.inl i) => Classical.choose (hMid i)
          | Sum.inr (Sum.inr α) => Classical.choose (hHighW α)
      have hNsW : ∀ b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high),
          (NsB b).width ≤ Wstar := by
        rintro (h | h)
        · exact hM₀W
        · rcases h with i | α
          · exact (Classical.choose_spec (hMid i)).1
          · exact (Classical.choose_spec (hHighW α)).1
      have hNsR : ∀ b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high),
          (NsB b).rho ≤ max 1 B0 * Gstar := by
        rintro (h | h)
        · exact hM₀R
        · rcases h with i | α
          · exact (Classical.choose_spec (hMid i)).2.1
          · exact (Classical.choose_spec (hHighW α)).2.1
      have hΨc : ∀ b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high), Continuous (Ψb b) := by
        rintro (h | h)
        · exact hcontΨ₀
        · rcases h with i | α
          · exact hcontΨr ↑i
          · exact hcontΨα ↑α
      have hNsE : ∀ b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high),
          LNN.supNormOn (LNN.cube d) (fun x => Ψb b x - (NsB b).toFun x / B0)
            ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        rintro (h | h)
        · exact hM₀e
        · rcases h with i | α
          · exact (Classical.choose_spec (hMid i)).2.2
          · exact (Classical.choose_spec (hHighW α)).2.2
      have hBlk0 : ∀ x : Fin d → ℝ, (∑ i : Fin 1, Ψb (Sum.inl i) x)
          = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x := by
        intro x
        calc (∑ i : Fin 1, Ψb (Sum.inl i) x)
            = Ψb (Sum.inl (0 : Fin 1)) x := Fin.sum_univ_one _
          _ = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x := rfl
      have hBlk1 : ∀ x : Fin d → ℝ,
          (∑ i : ↥(Finset.Icc 1 (min u d)), Ψb (Sum.inr (Sum.inl i)) x)
            = ∑ r ∈ Finset.Icc 1 (min u d),
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x := by
        intro x
        calc (∑ i : ↥(Finset.Icc 1 (min u d)), Ψb (Sum.inr (Sum.inl i)) x)
            = ∑ i : ↥(Finset.Icc 1 (min u d)),
                (fun r => PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x) ↑i :=
              Finset.sum_congr rfl (fun i _ => rfl)
          _ = ∑ r ∈ Finset.Icc 1 (min u d),
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x :=
              Finset.sum_coe_sort (Finset.Icc 1 (min u d)) (fun r =>
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)
      have hBlk2 : ∀ x : Fin d → ℝ, (∑ α : ↥high, Ψb (Sum.inr (Sum.inr α)) x)
          = ∑ α ∈ high,
              PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x := by
        intro x
        calc (∑ α : ↥high, Ψb (Sum.inr (Sum.inr α)) x)
            = ∑ α : ↥high,
                (fun a => PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) a x) ↑α :=
              Finset.sum_congr rfl (fun α _ => rfl)
          _ = ∑ α ∈ high,
              PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x :=
              Finset.sum_coe_sort high (fun a =>
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) a x)
  
      have hG3x : ∀ x : Fin d → ℝ, G3 x
          = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x
            + (∑ r ∈ Finset.Icc 1 (min u d),
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z : Fin d → ℝ => f z / B0) x)
            + (∑ α ∈ high,
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z : Fin d → ℝ => f z / B0) α x) := fun x => rfl
      have hSum : ∀ x : Fin d → ℝ, (∑ j : Fin m, Ψb (eB j) x) = G3 x := by
        intro x
        calc (∑ j : Fin m, Ψb (eB j) x)
            = ∑ b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high), Ψb b x :=
              Equiv.sum_comp eB (fun b => Ψb b x)
          _ = (∑ i : Fin 1, Ψb (Sum.inl i) x)
                + ∑ b : (↥(Finset.Icc 1 (min u d)) ⊕ ↥high), Ψb (Sum.inr b) x :=
              Fintype.sum_sum_type (fun b : (Fin 1 ⊕ ↥(Finset.Icc 1 (min u d)) ⊕ ↥high) =>
                Ψb b x)
          _ = (∑ i : Fin 1, Ψb (Sum.inl i) x)
                + ((∑ i : ↥(Finset.Icc 1 (min u d)), Ψb (Sum.inr (Sum.inl i)) x)
                  + ∑ α : ↥high, Ψb (Sum.inr (Sum.inr α)) x) := by
              rw [Fintype.sum_sum_type (fun b : (↥(Finset.Icc 1 (min u d)) ⊕ ↥high) =>
                Ψb (Sum.inr b) x)]
          _ = G3 x := by
              rw [hBlk0 x, hBlk1 x, hBlk2 x, hG3x x]
              ring
  
  
  
  
  
  
  
  
  
      have hcomp_of : ∀ (Ψ : Fin m → (Fin d → ℝ) → ℝ)
          (Ns : Fin m → LNN.FNNRep d (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))))
          (T : (Fin d → ℝ) → ℝ),
          (∀ j : Fin m, (Ns j).width ≤ Wstar) →
          (∀ j : Fin m, (Ns j).rho ≤ max 1 B0 * Gstar) →
          (∀ j : Fin m, Continuous (Ψ j)) →
          LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - T x)
              ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) →
          BddAbove ((fun x => |f x / B0 - T x|) '' LNN.cube d) →
          (∀ x ∈ LNN.cube d, (∑ j : Fin m, Ψ j x) = T x) →
          (∀ j : Fin m, LNN.supNormOn (LNN.cube d)
              (fun x => Ψ j x - (Ns j).toFun x / B0)
              ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s)) →
          ∃ (Ψ : Fin m → (Fin d → ℝ) → ℝ) (Ns : Fin m → LNN.FNNRep d
              (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
            (∀ j : Fin m, (Ns j).width ≤ Wstar) ∧
              (∀ j : Fin m, (Ns j).rho ≤ max 1 B0 * Gstar) ∧
              LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - ∑ j : Fin m, Ψ j x)
                ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) ∧
              (∀ j : Fin m, LNN.supNormOn (LNN.cube d)
                (fun x => Ψ j x - (Ns j).toFun x / B0)
                ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s)) ∧
              BddAbove ((fun x => |f x / B0 - ∑ j : Fin m, Ψ j x|) '' LNN.cube d) ∧
              (∀ j : Fin m,
                BddAbove ((fun x => |Ψ j x - (Ns j).toFun x / B0|) '' LNN.cube d)) := by
        intro Ψ Ns T hW hR hcont hT hbd hsum herr
        refine ⟨Ψ, Ns, hW, hR, hCj3 T hT _ hsum, herr, hCj5 T hbd _ hsum, ?_⟩
        intro j
        exact hbdd_div _ hL1 (Ψ j) (Ns j) (hcont j)
  
  
  
  
  
  
  
  
  
  
      have hcomp : ∃ (Ψ : Fin m → (Fin d → ℝ) → ℝ) (Ns : Fin m → LNN.FNNRep d
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
          (∀ j : Fin m, (Ns j).width ≤ Wstar) ∧
            (∀ j : Fin m, (Ns j).rho ≤ max 1 B0 * Gstar) ∧
            LNN.supNormOn (LNN.cube d) (fun x => f x / B0 - ∑ j : Fin m, Ψ j x)
              ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) ∧
            (∀ j : Fin m, LNN.supNormOn (LNN.cube d)
              (fun x => Ψ j x - (Ns j).toFun x / B0)
              ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s)) ∧
            BddAbove ((fun x => |f x / B0 - ∑ j : Fin m, Ψ j x|) '' LNN.cube d) ∧
            (∀ j : Fin m,
              BddAbove ((fun x => |Ψ j x - (Ns j).toFun x / B0|) '' LNN.cube d)) := by
        have hdec : ∃ (Ψ : Fin m → (Fin d → ℝ) → ℝ) (Ns : Fin m → LNN.FNNRep d
            (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))))),
            (∀ j : Fin m, (Ns j).width ≤ Wstar) ∧
              (∀ j : Fin m, (Ns j).rho ≤ max 1 B0 * Gstar) ∧
              (∀ j : Fin m, Continuous (Ψ j)) ∧
              (∀ x ∈ LNN.cube d, (∑ j : Fin m, Ψ j x) = G3 x) ∧
              (∀ j : Fin m, LNN.supNormOn (LNN.cube d)
                (fun x => Ψ j x - (Ns j).toFun x / B0)
                ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s)) := by
          exact ⟨fun j => Ψb (eB j), fun j => NsB (eB j),
            fun j => hNsW _, fun j => hNsR _, fun j => hΨc _,
            fun x _ => hSum x, fun j => hNsE _⟩
        obtain ⟨Ψ, Ns, hW, hR, hcont, hsum, herr⟩ := hdec
        exact hcomp_of Ψ Ns G3 hW hR hcont hG3_bound hG3_bdd hsum herr
      obtain ⟨Ψ, Ns, hWc, hRc, hΨs, hEcs, hΨbd, hEcbd⟩ := hcomp
      have hΨ : ∀ x ∈ LNN.cube d, |f x / B0 - ∑ j : Fin m, Ψ j x|
          ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) := by
        intro x hx
        exact le_trans (le_csSup hΨbd ⟨x, hx, rfl⟩) hΨs
      have hEc : ∀ j : Fin m, ∀ x ∈ LNN.cube d,
          |Ψ j x - (Ns j).toFun x / B0| ≤ C₅ * ((2 : ℝ) ^ J) ^ (-s) := by
        intro j x hx
        exact le_trans (le_csSup (hEcbd j) ⟨x, hx, rfl⟩) (hEcs j)
      have hsum_C : (∑ _j : Fin m, C₅ * ((2 : ℝ) ^ J) ^ (-s))
          = C₆ * ((2 : ℝ) ^ J) ^ (-s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hC6eq : C₆ = (m : ℝ) * C₅ := rfl
        rw [hC6eq]
        ring
      have hG1 : (1 : ℝ) ≤ max 1 B0 * Gstar := by
        have h1 : (1 : ℝ) ≤ max 1 B0 := le_max_left _ _
        have h2 : (0 : ℝ) ≤ max 1 B0 := le_trans zero_le_one h1
        calc (1 : ℝ) = 1 * 1 := (mul_one (1 : ℝ)).symm
          _ ≤ max 1 B0 * Gstar := mul_le_mul h1 hGstar1 zero_le_one h2
      obtain ⟨N, hNto, hNW, hNR⟩ :=
        statopia_math_node_2239941350_0af6fb80 d
          (Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))) m hd hL1 hm1 Wstar hWstar1
          (max 1 B0 * Gstar) hG1 Ns hWc hRc
      have hR' : N.rho ≤ max 1 B0 * Gapp := by
        have h : (m : ℝ) * (max 1 B0 * Gstar) = max 1 B0 * Gapp := by
          rw [show Gapp = (m : ℝ) * Gstar from rfl]
          ring
        exact h ▸ hNR
      have hNRs : ∀ x : Fin d → ℝ, N.toFun x = B0 * (N.toFun x / B0) := fun x => by
        rw [mul_comm B0 (N.toFun x / B0)]
        exact (div_mul_cancel₀ (N.toFun x) (ne_of_gt hB0pos)).symm
      have hK : ∀ x ∈ LNN.cube d,
          |f x / B0 - N.toFun x / B0| ≤ (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) := by
        intro x hx
        have hsumstep : |(∑ j : Fin m, Ψ j x) - N.toFun x / B0|
            ≤ C₆ * ((2 : ℝ) ^ J) ^ (-s) := by
          rw [congrFun hNto x, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          exact le_trans (Finset.sum_le_sum (fun j _ => hEc j x hx)) (le_of_eq hsum_C)
        have hkey : f x / B0 - N.toFun x / B0
            = (f x / B0 - ∑ j : Fin m, Ψ j x)
              + ((∑ j : Fin m, Ψ j x) - N.toFun x / B0) := by ring
        rw [hkey]
        refine le_trans (abs_add_le _ _) ?_
        have htot : Cqe * ((2 : ℝ) ^ J) ^ (-s) + C₆ * ((2 : ℝ) ^ J) ^ (-s)
            = (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) := by ring
        calc |f x / B0 - ∑ j : Fin m, Ψ j x|
              + |(∑ j : Fin m, Ψ j x) - N.toFun x / B0|
            ≤ Cqe * ((2 : ℝ) ^ J) ^ (-s) + C₆ * ((2 : ℝ) ^ J) ^ (-s) :=
              add_le_add (hΨ x hx) hsumstep
          _ = (Cqe + C₆) * ((2 : ℝ) ^ J) ^ (-s) := htot
      exact ⟨N, hNW, hR', hfinal_sup (fun y : Fin d → ℝ => N.toFun y / B0) N hNRs hK⟩
  /- @proof-region region.root.3441410e45c5 end -/

end Statlib.Imported

-- Paper root revision d01cc52a-fffd-428e-b798-a29b29d0d5f6

