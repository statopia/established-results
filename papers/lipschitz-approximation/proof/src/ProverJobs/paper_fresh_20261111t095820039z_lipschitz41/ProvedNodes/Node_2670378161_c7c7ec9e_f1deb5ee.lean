import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1508758388_f1884a96_6d2de2e9
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_480077032_345efa6f_e6438037
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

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
open PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2670378161_c7c7ec9e : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (L W : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W) (Gamma : ℝ) (hGamma : 1 ≤ Gamma)
    (M : (Fin d → ℝ) → ℝ)
    (hM : M ∈ PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.SSNN
      d L W Gamma),
    ∃ N : LNN.FNNRep d L,
      (∀ x : Fin d → ℝ, x ∈ LNN.cube d → N.toFun x = M x) ∧
      N.width ≤ W ∧
      N.rho ≤ Gamma ∧
      (∀ (g : (Fin d → ℝ) → ℝ) (eps : ℝ),
        (∀ x : Fin d → ℝ, x ∈ LNN.cube d → |M x - g x| ≤ eps) →
          ∀ x : Fin d → ℝ, x ∈ LNN.cube d → |N.toFun x - g x| ≤ eps) ∧
      (∀ g : (Fin d → ℝ) → ℝ,
        LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - g x) =
          sSup ((fun x => |M x - g x|) '' (Set.Icc (0 : Fin d → ℝ) 1))) := by
  /- @proof-region region.target-node.session.7d1dc4198e55650b begin -/
  intro d hd s hs L W hL hW Gamma hGamma M hM
  simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.SSNN,
    Set.mem_setOf_eq] at hM
  obtain ⟨hFNN, Nm, hw, hev, hrho⟩ := hM
  have hcube : LNN.cube d = Set.Icc (0 : Fin d → ℝ) 1 := by
    ext x
    simp [LNN.cube, Pi.le_def]
  let tailP : ∀ {e f : ℕ} (N' : LNN.FNNRep e f), Finset (Finset (Fin (N'.p 0))) → ℝ :=
    fun {e f} N' I0 =>
      ∏ l ∈ Finset.range (f + 1),
        sSup {r : ℝ | ∃ I ∈ N'.vertexFam (l + 1),
          ∃ J ∈ (if h : l = 0 then h.symm ▸ I0 else N'.vertexFam l),
          r = subOpNorm (N'.W l) I J}
  have hTail : ∀ {e f : ℕ} (N' : LNN.FNNRep e f),
      tailP N' {(Finset.univ : Finset (Fin (N'.p 0)))} = N'.rho := by
    intro e f N'
    have hvf : N'.vertexFam 0 = {(Finset.univ : Finset (Fin (N'.p 0)))} := by
      simp [vertexFam, vertexFamAux]
    apply Finset.prod_congr rfl
    intro l _
    split_ifs with h
    · subst h
      unfold ssnpLayer
      rw [hvf]
    · rfl



  have key : ∀ {e f : ℕ}, 1 ≤ e →
      (Np : PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.Net e f) →
      ∃ N' : LNN.FNNRep e f,
        (∀ x : Fin e → ℝ, N'.toFun x = Np.eval (fun i => max (x i) 0)) ∧
        N'.width ≤ Np.width ∧
        (∀ (I0 : Finset (Finset (Fin e))),
          tailP N' (I0.image (fun K => K.image (Fin.cast N'.hp_zero.symm)))
            ≤ max (Np.rhoAux I0) 0) := by
    intro e f he Np
    refine PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.Net.rec
      (motive := fun e f Np => 1 ≤ e → ∃ N' : LNN.FNNRep e f,
        (∀ x : Fin e → ℝ, N'.toFun x = Np.eval (fun i => max (x i) 0)) ∧
        N'.width ≤ Np.width ∧
        (∀ (I0 : Finset (Finset (Fin e))),
          tailP N' (I0.image (fun K => K.image (Fin.cast N'.hp_zero.symm)))
            ≤ max (Np.rhoAux I0) 0)) ?_ ?_ Np he

    · intro g W₀ b₀ he'
      let pf : ℕ → ℕ := fun k => match k with | 0 => g | (k + 1) => 1
      have hpos : ∀ l, l ≤ 0 + 1 → 1 ≤ pf l := by
        intro l hl
        cases l with
        | zero => exact he'
        | succ k => exact le_refl 1
      let Nr : LNN.FNNRep g 0 :=
        { p := pf
          hp_pos := hpos
          hp_zero := rfl
          hp_last := rfl
          W := fun l => match l with | 0 => W₀ | (l + 1) => 0
          b := fun l => match l with | 0 => b₀ | (l + 1) => 0 }
      refine ⟨Nr, ?_, ?_, ?_⟩
      · intro x
        rfl
      · show (Finset.range (0 + 2)).sup pf ≤ max g 1
        apply Finset.sup_le
        intro l hl
        cases l with
        | zero => exact le_max_left g 1
        | succ k => exact le_max_right g 1
      · intro I0
        have heid : ∀ i : Fin g, Fin.cast Nr.hp_zero.symm i = i := fun i => Fin.ext rfl
        have himgK : ∀ K : Finset (Fin g), K.image (Fin.cast Nr.hp_zero.symm) = K := by
          intro K
          ext i
          constructor
          · intro hi
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
            rwa [heid a]
          · intro hi
            exact Finset.mem_image.mpr ⟨i, hi, heid i⟩
        have hfun : (fun K : Finset (Fin g) => K.image (Fin.cast Nr.hp_zero.symm)) = id := by
          funext K
          exact himgK K
        rw [hfun, Finset.image_id]
        have hvf1 : Nr.vertexFam 1 = {(Finset.univ : Finset (Fin 1))} := by
          simp [vertexFam, vertexFamAux]
        have hsub : ∀ (I : Finset (Fin 1)) (J : Finset (Fin g)), subOpNorm (Nr.W 0) I J =
            opNormSpectral (W₀.submatrix (fun i : ↥I => (i : Fin 1))
              (fun j : ↥J => (j : Fin g))) := by
          intro I J
          exact statopia_math_node_480077032_345efa6f ((Nr.W 0).submatrix
            (fun i : ↥I => (i : Fin 1)) (fun j : ↥J => (j : Fin g)))
        have htail : tailP Nr I0 = sSup {r : ℝ | ∃ I ∈ Nr.vertexFam 1, ∃ J ∈ I0,
            r = subOpNorm (Nr.W 0) I J} := by
          show (∏ l ∈ Finset.range (0 + 1), sSup {r : ℝ | ∃ I ∈ Nr.vertexFam (l + 1),
            ∃ J ∈ (if h : l = 0 then h.symm ▸ I0 else Nr.vertexFam l),
            r = subOpNorm (Nr.W l) I J}) = _
          rw [Finset.prod_range_succ']
          simp
          rfl
        have hset : {r : ℝ | ∃ I ∈ Nr.vertexFam 1, ∃ J ∈ I0, r = subOpNorm (Nr.W 0) I J}
            = {c : ℝ | ∃ I ∈ ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))),
                ∃ J ∈ I0, c = opNormSpectral (W₀.submatrix (fun i : ↥I => (i : Fin 1))
                  (fun j : ↥J => (j : Fin g)))} := by
          simp only [hvf1, hsub]
          rfl
        have hss : ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W₀
            = sSup {c : ℝ | ∃ I ∈ ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))),
                ∃ J ∈ I0, c = opNormSpectral (W₀.submatrix (fun i : ↥I => (i : Fin 1))
                  (fun j : ↥J => (j : Fin g)))} := rfl
        rw [htail, hset, ← hss]
        exact le_max_left _ _

    · intro g D m W₀ b₀ rest ih he'
      by_cases hm : 1 ≤ m
      · obtain ⟨Nr, hval, hwid, hrho⟩ := ih hm
        let pz : ℕ → ℕ := fun k => match k with | 0 => g | (k + 1) => Nr.p k
        have hposz : ∀ l, l ≤ D + 1 + 1 → 1 ≤ pz l := by
          intro l hl
          cases l with
          | zero => exact he'
          | succ k => exact Nr.hp_pos k (by omega)
        let Nz : LNN.FNNRep g (D + 1) :=
          { p := pz
            hp_pos := hposz
            hp_zero := rfl
            hp_last := Nr.hp_last
            W := fun l => match l with
              | 0 => W₀.submatrix (fun i => Fin.cast Nr.hp_zero i) id
              | (l + 1) => Nr.W l
            b := fun l => match l with
              | 0 => fun i => b₀ (Fin.cast Nr.hp_zero i)
              | (l + 1) => Nr.b l }
        refine ⟨Nz, ?_, ?_, ?_⟩
        · intro x
          have hbase : ∀ i : Fin (Nr.p 0),
              Nz.evalAux (fun i => x (Fin.cast Nz.hp_zero i)) 1 i
                = (∑ j : Fin g, W₀ (Fin.cast Nr.hp_zero i) j * max (x j) 0)
                    + b₀ (Fin.cast Nr.hp_zero i) := by
            intro i
            rfl
          let v : Fin (Nr.p 0) → ℝ := Nz.evalAux (fun i => x (Fin.cast Nz.hp_zero i)) 1
          have hstep : ∀ k, Nz.evalAux (fun i => x (Fin.cast Nz.hp_zero i)) (k + 1) = Nr.evalAux v k := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              show (fun i => (Nr.W k).mulVec
                    (fun j => max (Nz.evalAux (fun i => x (Fin.cast Nz.hp_zero i)) (k + 1) j) 0) i
                    + Nr.b k i) = Nr.evalAux v (k + 1)
              rw [ihk]
              rfl
          have hreluinv : ∀ (u u' : Fin (Nr.p 0) → ℝ),
              (fun j => max (u j) 0) = (fun j => max (u' j) 0) →
              ∀ k, Nr.evalAux u (k + 1) = Nr.evalAux u' (k + 1) := by
            intro u u' h k
            induction k with
            | zero =>
              show (fun i => (Nr.W 0).mulVec (fun j => max (u j) 0) i + Nr.b 0 i)
                = (fun i => (Nr.W 0).mulVec (fun j => max (u' j) 0) i + Nr.b 0 i)
              rw [h]
            | succ k ihk =>
              show (fun i => (Nr.W (k + 1)).mulVec (fun j => max (Nr.evalAux u (k + 1) j) 0) i
                    + Nr.b (k + 1) i)
                = (fun i => (Nr.W (k + 1)).mulVec (fun j => max (Nr.evalAux u' (k + 1) j) 0) i
                    + Nr.b (k + 1) i)
              rw [ihk]
          have hvv : (fun j => max (v j) 0) =
              (fun j => max ((fun k : Fin m => max ((∑ j' : Fin g, W₀ k j' * max (x j') 0) + b₀ k) 0)
                (Fin.cast Nr.hp_zero j)) 0) := by
            funext j
            show max (Nz.evalAux (fun i => x (Fin.cast Nz.hp_zero i)) 1 j) 0
              = max (max ((∑ j' : Fin g, W₀ (Fin.cast Nr.hp_zero j) j' * max (x j') 0)
                  + b₀ (Fin.cast Nr.hp_zero j)) 0) 0
            rw [hbase j]
            rw [max_assoc, max_self]
          have hmain : Nz.toFun x =
              Nr.toFun (fun k : Fin m => max ((∑ j : Fin g, W₀ k j * max (x j) 0) + b₀ k) 0) := by
            show (Nz.evalAux (fun i : Fin (pz 0) => x (Fin.cast Nz.hp_zero i)) (D + 1 + 1))
                (Fin.cast Nz.hp_last.symm (0 : Fin 1))
              = (Nr.evalAux (fun i : Fin (Nr.p 0) =>
                  (fun k : Fin m => max ((∑ j : Fin g, W₀ k j * max (x j) 0) + b₀ k) 0)
                    (Fin.cast Nr.hp_zero i)) (D + 1))
                (Fin.cast Nr.hp_last.symm (0 : Fin 1))
            rw [hstep (D + 1)]
            rw [hreluinv v _ hvv D]
          rw [hmain, hval]
          congr 1
          funext i
          show max (max ((∑ j : Fin g, W₀ i j * max (x j) 0) + b₀ i) 0) 0
            = max ((∑ j : Fin g, W₀ i j * max (x j) 0) + b₀ i) 0
          rw [max_assoc, max_self]
        · show (Finset.range (D + 1 + 2)).sup pz ≤ max g (Net.width rest)
          apply Finset.sup_le
          intro l hl
          rw [Finset.mem_range] at hl
          cases l with
          | zero => exact le_max_left g _
          | succ k =>
            have hsup : Nr.p k ≤ (Finset.range (D + 2)).sup Nr.p := by
              apply Finset.le_sup
              rw [Finset.mem_range]
              omega
            exact le_trans (le_trans hsup hwid) (le_max_right g _)
        · intro I0
          let A : ℝ := ssnpNorm (admissibleIdx W₀ b₀) I0 W₀
          let T : ℝ := tailP Nr ((admissibleIdx W₀ b₀).image
            (fun K => K.image (Fin.cast Nr.hp_zero.symm)))
          let Jz : Finset (Finset (Fin (Nz.p 0))) :=
            I0.image (fun K => K.image (Fin.cast Nz.hp_zero.symm))
          have hsplit : tailP Nz Jz
              = (∏ l ∈ Finset.range (D + 1), Nz.ssnpLayer (l + 1))
                * sSup {r : ℝ | ∃ I ∈ Nz.vertexFam 1, ∃ J ∈ Jz,
                    r = subOpNorm (Nz.W 0) I J} := by
            show (∏ l ∈ Finset.range (D + 1 + 1), sSup {r : ℝ | ∃ I ∈ Nz.vertexFam (l + 1),
              ∃ J ∈ (if h : l = 0 then h.symm ▸ Jz else Nz.vertexFam l),
              r = subOpNorm (Nz.W l) I J}) = _
            rw [Finset.prod_range_succ']
            congr 1
          have hzfam : Nz.vertexFam 1 = (admissibleIdx W₀ b₀).image
              (fun K => K.image (Fin.cast Nr.hp_zero.symm)) := by
            have hiff : ∀ (i j : Fin m),
                ((W₀ i, b₀ i) ≠ -(W₀ j, b₀ j))
                  ↔ ¬((∀ k, W₀ i k = -W₀ j k) ∧ b₀ i = -b₀ j) := by
              intro i j
              simp [Prod.ext_iff, funext_iff]
            have hee : ∀ i : Fin m, Fin.cast Nr.hp_zero (Fin.cast Nr.hp_zero.symm i) = i :=
              fun i => Fin.ext rfl
            have hee' : ∀ i : Fin (Nr.p 0),
                Fin.cast Nr.hp_zero.symm (Fin.cast Nr.hp_zero i) = i := fun i => Fin.ext rfl
            have hWa : ∀ a : Fin m,
                (W₀.submatrix (fun i => Fin.cast Nr.hp_zero i) id)
                  (Fin.cast Nr.hp_zero.symm a) = W₀ a := by
              intro a
              show W₀ (Fin.cast Nr.hp_zero (Fin.cast Nr.hp_zero.symm a)) = W₀ a
              rw [hee a]
            have hba : ∀ a : Fin m,
                b₀ (Fin.cast Nr.hp_zero (Fin.cast Nr.hp_zero.symm a)) = b₀ a := by
              intro a
              rw [hee a]
            show idxFamily (W₀.submatrix (fun i => Fin.cast Nr.hp_zero i) id)
                (fun i => b₀ (Fin.cast Nr.hp_zero i)) =
              (admissibleIdx W₀ b₀).image (fun K => K.image (Fin.cast Nr.hp_zero.symm))
            apply Finset.ext
            intro I
            simp only [idxFamily, admissibleIdx, Finset.mem_filter, Finset.mem_univ,
              Finset.mem_powerset, Finset.mem_image, Finset.subset_univ, true_and]
            constructor
            · rintro hI
              refine ⟨I.image (Fin.cast Nr.hp_zero), ?_, ?_⟩
              · intro i hi j hj hij
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
                obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
                exact (hiff (Fin.cast Nr.hp_zero a) (Fin.cast Nr.hp_zero c)).mpr
                  (hI a ha c hc (fun hac => hij (by rw [hac])))
              · rw [Finset.image_image, show (Fin.cast Nr.hp_zero.symm ∘ Fin.cast Nr.hp_zero) = id from
                  funext (fun i => hee' i), Finset.image_id]
            · rintro ⟨K, hK, rfl⟩
              intro i hi j hj hij
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
              have hac : a ≠ c := fun h => hij (by rw [h])
              rw [hWa a, hWa c, hba a, hba c]
              exact (hiff a c).mp (hK a ha c hc hac)
          have hJz : Jz = I0 := by
            show I0.image (fun K => K.image (Fin.cast Nz.hp_zero.symm)) = I0
            have heid : ∀ i : Fin g, Fin.cast Nz.hp_zero.symm i = i := fun i => Fin.ext rfl
            have himgK : ∀ K : Finset (Fin g), K.image (Fin.cast Nz.hp_zero.symm) = K := by
              intro K
              ext i
              constructor
              · intro hi
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
                rwa [heid a]
              · intro hi
                exact Finset.mem_image.mpr ⟨i, hi, heid i⟩
            have hfun : (fun K : Finset (Fin g) => K.image (Fin.cast Nz.hp_zero.symm)) = id := by
              funext K
              exact himgK K
            rw [hfun, Finset.image_id]
          have hL0 : sSup {r : ℝ | ∃ I ∈ Nz.vertexFam 1, ∃ J ∈ Jz,
              r = subOpNorm (Nz.W 0) I J} = A := by
            have hee : ∀ a : Fin m, Fin.cast Nr.hp_zero (Fin.cast Nr.hp_zero.symm a) = a :=
              fun a => Fin.ext rfl
            have hee' : ∀ i : Fin (Nr.p 0),
                Fin.cast Nr.hp_zero.symm (Fin.cast Nr.hp_zero i) = i := fun i => Fin.ext rfl
            have hpt : ∀ (K : Finset (Fin m)) (J' : Finset (Fin g)),
                subOpNorm (Nz.W 0) (K.image (Fin.cast Nr.hp_zero.symm)) J'
                  = opNormSpectral (W₀.submatrix (fun i : ↥K => (i : Fin m))
                      (fun j : ↥J' => (j : Fin g))) := by
              intro K J'
              have hmem : ∀ i : ↥(K.image (Fin.cast Nr.hp_zero.symm)),
                  Fin.cast Nr.hp_zero (i : Fin (Nr.p 0)) ∈ K := by
                intro i
                obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp i.2
                rw [← hae, hee a]
                exact ha
              let ψ : ↥K ≃ ↥(K.image (Fin.cast Nr.hp_zero.symm)) :=
                { toFun := fun a => ⟨Fin.cast Nr.hp_zero.symm (a : Fin m),
                    Finset.mem_image.mpr ⟨(a : Fin m), a.2, rfl⟩⟩
                  invFun := fun i => ⟨Fin.cast Nr.hp_zero (i : Fin (Nr.p 0)), hmem i⟩
                  left_inv := fun a => Subtype.ext (hee (a : Fin m))
                  right_inv := fun i => Subtype.ext (hee' (i : Fin (Nr.p 0))) }
              calc subOpNorm (Nz.W 0) (K.image (Fin.cast Nr.hp_zero.symm)) J'
                  = opNormSpectral ((Nz.W 0).submatrix
                      (fun i : ↥(K.image (Fin.cast Nr.hp_zero.symm)) => (i : Fin (Nr.p 0)))
                      (fun j : ↥J' => (j : Fin g))) :=
                    statopia_math_node_480077032_345efa6f ((Nz.W 0).submatrix
                      (fun i : ↥(K.image (Fin.cast Nr.hp_zero.symm)) => (i : Fin (Nr.p 0)))
                      (fun j : ↥J' => (j : Fin g)))
                _ = opNormSpectral ((W₀.submatrix (fun i : ↥K => (i : Fin m))
                      (fun j : ↥J' => (j : Fin g))).submatrix (⇑ψ.symm)
                        (⇑(Equiv.refl ↥J').symm)) := rfl
                _ = opNormSpectral (W₀.submatrix (fun i : ↥K => (i : Fin m))
                      (fun j : ↥J' => (j : Fin g))) :=
                    statopia_math_node_1508758388_f1884a96 ↥K ↥J'
                      ↥(K.image (Fin.cast Nr.hp_zero.symm)) ↥J' ψ (Equiv.refl ↥J') _
            have hset : {r : ℝ | ∃ I ∈ Nz.vertexFam 1, ∃ J ∈ Jz, r = subOpNorm (Nz.W 0) I J}
                = {c : ℝ | ∃ K ∈ admissibleIdx W₀ b₀, ∃ J' ∈ I0,
                    c = opNormSpectral (W₀.submatrix (fun i : ↥K => (i : Fin m))
                      (fun j : ↥J' => (j : Fin g)))} := by
              rw [hzfam, hJz]
              ext c
              simp only [Set.mem_setOf_eq, Finset.mem_image]
              constructor
              · rintro ⟨I, ⟨⟨K, hK, rfl⟩, J', hJ', hc⟩⟩
                exact ⟨K, hK, J', hJ', hc.trans (hpt K J')⟩
              · rintro ⟨K, hK, J', hJ', hc⟩
                exact ⟨K.image (Fin.cast Nr.hp_zero.symm), ⟨⟨K, hK, rfl⟩, J', hJ',
                  hc.trans (hpt K J').symm⟩⟩
            have hss : A = sSup {c : ℝ | ∃ K ∈ admissibleIdx W₀ b₀, ∃ J' ∈ I0,
                c = opNormSpectral (W₀.submatrix (fun i : ↥K => (i : Fin m))
                  (fun j : ↥J' => (j : Fin g)))} := rfl
            rw [hset, ← hss]
          have hTL : (∏ l ∈ Finset.range (D + 1), Nz.ssnpLayer (l + 1)) = T := by
            have hstep : ∀ k, Nz.vertexFam (k + 1 + 1) = Nr.vertexFam (k + 1) := by
              intro k
              by_cases h : k + 1 = D + 1
              · have h2 : k + 1 + 1 = D + 1 + 1 := by omega
                simp only [vertexFam, if_pos h, if_pos h2]
              · have h2 : ¬ (k + 1 + 1 = D + 1 + 1) := by omega
                simp only [vertexFam, if_neg h, if_neg h2, vertexFamAux]
                rfl
            show (∏ l ∈ Finset.range (D + 1), Nz.ssnpLayer (l + 1))
              = ∏ l ∈ Finset.range (D + 1), sSup {r : ℝ | ∃ I ∈ Nr.vertexFam (l + 1),
                  ∃ J ∈ (if h : l = 0 then h.symm ▸ ((admissibleIdx W₀ b₀).image
                    (fun K => K.image (Fin.cast Nr.hp_zero.symm))) else Nr.vertexFam l),
                  r = subOpNorm (Nr.W l) I J}
            apply Finset.prod_congr rfl
            intro l _
            cases l with
            | zero =>
              show sSup {r : ℝ | ∃ I ∈ Nz.vertexFam (0 + 1 + 1), ∃ J ∈ Nz.vertexFam (0 + 1),
                  r = subOpNorm (Nz.W (0 + 1)) I J}
                = sSup {r : ℝ | ∃ I ∈ Nr.vertexFam (0 + 1),
                    ∃ J ∈ ((admissibleIdx W₀ b₀).image
                      (fun K => K.image (Fin.cast Nr.hp_zero.symm))),
                    r = subOpNorm (Nr.W 0) I J}
              rw [hstep 0]
              rw [show Nz.vertexFam (0 + 1) = (admissibleIdx W₀ b₀).image
                  (fun K => K.image (Fin.cast Nr.hp_zero.symm)) from hzfam]
            | succ k =>
              show sSup {r : ℝ | ∃ I ∈ Nz.vertexFam (k + 1 + 1 + 1),
                  ∃ J ∈ Nz.vertexFam (k + 1 + 1),
                  r = subOpNorm (Nz.W (k + 1 + 1)) I J}
                = sSup {r : ℝ | ∃ I ∈ Nr.vertexFam (k + 1 + 1), ∃ J ∈ Nr.vertexFam (k + 1),
                    r = subOpNorm (Nr.W (k + 1)) I J}
              rw [hstep (k + 1), hstep k]
          have hA : 0 ≤ A := by
            show 0 ≤ ssnpNorm (admissibleIdx W₀ b₀) I0 W₀
            apply Real.sSup_nonneg
            rintro c ⟨I, -, J, -, rfl⟩
            apply Real.sSup_nonneg
            rintro c2 ⟨x, -, rfl⟩
            exact Real.sqrt_nonneg _
          have hT := hrho (admissibleIdx W₀ b₀)
          have hgoal : tailP Nz Jz ≤ max (A * Net.rhoAux rest (admissibleIdx W₀ b₀)) 0 := by
            rw [hsplit, hTL, hL0, mul_comm T A]
            by_cases hp : 0 ≤ Net.rhoAux rest (admissibleIdx W₀ b₀)
            · have h2 : T ≤ Net.rhoAux rest (admissibleIdx W₀ b₀) := by
                simpa [max_eq_left hp] using hT
              calc A * T ≤ A * Net.rhoAux rest (admissibleIdx W₀ b₀) :=
                    mul_le_mul_of_nonneg_left h2 hA
                _ ≤ max (A * Net.rhoAux rest (admissibleIdx W₀ b₀)) 0 := le_max_left _ _
            · have hplt : Net.rhoAux rest (admissibleIdx W₀ b₀) < 0 := not_le.mp hp
              have h2 : T ≤ 0 := by simpa [max_eq_right (le_of_lt hplt)] using hT
              have h3 : A * T ≤ 0 := by nlinarith [hA, h2]
              have h4 : A * Net.rhoAux rest (admissibleIdx W₀ b₀) ≤ 0 := by
                nlinarith [hA, hplt]
              rw [max_eq_right h4]
              exact h3
          have hpkg : Net.rhoAux (Net.step m W₀ b₀ rest) I0
              = A * Net.rhoAux rest (admissibleIdx W₀ b₀) := rfl
          rw [hpkg]
          exact hgoal
      · have hm0 : m = 0 := by omega
        let c : ℝ := rest.eval (fun k : Fin m => 0)
        let pfz : ℕ → ℕ := fun k => match k with | 0 => g | (k + 1) => 1
        have hposz2 : ∀ l, l ≤ D + 1 + 1 → 1 ≤ pfz l := by
          intro l hl
          cases l with
          | zero => exact he'
          | succ k => exact le_refl 1
        let Nz2 : LNN.FNNRep g (D + 1) :=
          { p := pfz
            hp_pos := hposz2
            hp_zero := rfl
            hp_last := rfl
            W := fun _ _ _ => 0
            b := fun l _ => if l = D + 1 then c else 0 }
        have hWz : ∀ l, Nz2.W l = 0 := fun l => rfl
        refine ⟨Nz2, ?_, ?_, ?_⟩
        · intro x
          have hc : (Net.step m W₀ b₀ rest).eval (fun i => max (x i) 0) = c := by
            show rest.eval (fun k => max ((∑ j, W₀ k j * max (x j) 0) + b₀ k) 0)
              = rest.eval (fun k : Fin m => 0)
            congr 1
            funext k
            exfalso
            have hk := k.isLt
            omega
          rw [hc]
          show (Nz2.evalAux (fun i : Fin (pfz 0) => x (Fin.cast Nz2.hp_zero i)) (D + 1 + 1))
              (Fin.cast Nz2.hp_last.symm (0 : Fin 1)) = c
          have hb : Nz2.evalAux (fun i : Fin (pfz 0) => x (Fin.cast Nz2.hp_zero i)) (D + 1 + 1)
              = Nz2.b (D + 1) := by
            funext i
            show (Nz2.W (D + 1)).mulVec
                (fun j => max (Nz2.evalAux (fun i : Fin (pfz 0) => x (Fin.cast Nz2.hp_zero i))
                  (D + 1) j) 0) i + Nz2.b (D + 1) i = Nz2.b (D + 1) i
            rw [hWz (D + 1)]
            simp
          rw [hb]
          show (if D + 1 = D + 1 then c else 0) = c
          simp
        · show (Finset.range (D + 1 + 2)).sup pfz ≤ max g (Net.width rest)
          apply Finset.sup_le
          intro l hl
          cases l with
          | zero => exact le_max_left g _
          | succ k => exact le_trans he' (le_max_left g _)
        · intro I0
          have hz : ∀ l ∈ Finset.range (D + 1 + 1), sSup {r : ℝ | ∃ I ∈ Nz2.vertexFam (l + 1),
              ∃ J ∈ (if h : l = 0 then h.symm ▸ (I0.image (fun K => K.image (Fin.cast Nz2.hp_zero.symm)))
                else Nz2.vertexFam l),
              r = subOpNorm (Nz2.W l) I J} = 0 := by
            intro l _
            apply le_antisymm
            · apply Real.sSup_le _ le_rfl
              rintro r ⟨I, -, J, -, rfl⟩
              simp [subOpNorm]
              rw [hWz l]
              rfl
            · apply Real.sSup_nonneg
              rintro r ⟨I, -, J, -, rfl⟩
              simp [subOpNorm]
          have hfac : tailP Nz2 (I0.image (fun K => K.image (Fin.cast Nz2.hp_zero.symm))) = 0 := by
            show (∏ l ∈ Finset.range (D + 1 + 1), sSup {r : ℝ | ∃ I ∈ Nz2.vertexFam (l + 1),
              ∃ J ∈ (if h : l = 0 then h.symm ▸ (I0.image (fun K => K.image (Fin.cast Nz2.hp_zero.symm)))
                else Nz2.vertexFam l),
              r = subOpNorm (Nz2.W l) I J}) = 0
            rw [Finset.prod_congr rfl hz]
            simp
          rw [hfac]
          exact le_max_right _ _

  have hrelu : ∀ x : Fin d → ℝ, x ∈ LNN.cube d → (fun i => max (x i) 0) = x := by
    intro x hx
    funext i
    have h0 : 0 ≤ x i := Pi.le_def.mp (Set.mem_Icc.mp (hcube ▸ hx)).1 i
    exact le_antisymm (max_le le_rfl h0) (le_max_left _ _)
  obtain ⟨N', hval, hwid, hfam⟩ := key hd Nm
  refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hval x, hrelu x hx, hev]
  · exact le_trans hwid hw
  · have himgU : (Finset.univ : Finset (Fin d)).image (Fin.cast N'.hp_zero.symm) =
        (Finset.univ : Finset (Fin (N'.p 0))) := by
      ext i
      constructor
      · intro _
        exact Finset.mem_univ i
      · intro _
        exact Finset.mem_image.mpr ⟨Fin.cast N'.hp_zero i, Finset.mem_univ _, Fin.ext rfl⟩
    have himg : ({(Finset.univ : Finset (Fin d))} : Finset (Finset (Fin d))).image
        (fun K => K.image (Fin.cast N'.hp_zero.symm)) =
        {(Finset.univ : Finset (Fin (N'.p 0)))} := by
      rw [Finset.image_singleton, himgU]
    have hfamu := hfam {(Finset.univ : Finset (Fin d))}
    rw [himg] at hfamu
    have hpr : tailP N' {(Finset.univ : Finset (Fin (N'.p 0)))} ≤ Gamma :=
      le_trans hfamu (max_le hrho (by linarith))
    rwa [← hTail N']

  · intro g eps hg x hx
    rw [hval x, hrelu x hx, hev]
    exact hg x hx
  · intro g
    rw [hcube]
    unfold LNN.supNormOn
    congr 1
    apply Set.image_congr
    intro x hx
    show |N'.toFun x - g x| = |M x - g x|
    rw [hval x, hrelu x (hcube.symm ▸ hx), hev]


  /- @proof-region region.target-node.session.7d1dc4198e55650b end -/

end Statlib.Imported

