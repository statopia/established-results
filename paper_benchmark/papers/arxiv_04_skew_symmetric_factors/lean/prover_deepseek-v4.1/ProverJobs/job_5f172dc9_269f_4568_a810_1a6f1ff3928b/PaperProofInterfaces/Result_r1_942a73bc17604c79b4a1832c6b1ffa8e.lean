import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

theorem Theorem_3_2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex,
      MeasureTheory.MemLp (upperTriX ε p) (4 : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = σ ^ 2)
    (r : ℕ) (θ : Fin r → ℝ)
    (hθ_pos : ∀ j : Fin r, 0 < θ j)
    (hθ_anti : Antitone θ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)) :
    ∀ᵐ ω ∂μ,
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto (fun n => matrixEigenvalueProcess θ u v ε n j ω) atTop
          (𝓝 (thetaAt θ j + σ ^ 2 / thetaAt θ j))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v ε n (supercriticalCount σ θ + k) ω)
          atTop (𝓝 (2 * σ))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto (fun n => matrixEigenvalueProcess θ u v ε n (n - j + 1) ω) atTop
          (𝓝 (-(thetaAt θ j + σ ^ 2 / thetaAt θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v ε n
            (n - (supercriticalCount σ θ + k) + 1) ω)
          atTop (𝓝 (-(2 * σ))))
:= by
  /- @proof-region region.root.bde22732d156 begin -/
  filter_upwards [finite_fourth_truncation_positive_limits_d0dc4ba8 σ hσ ε hε_meas
    hε_indep hε_ident hε_memLp hε_mean hε_second r θ hθ_pos hθ_anti u v h_ortho]
    with ω hω
  have hsym_all :
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v ε n (n - j + 1) ω) atTop
          (𝓝 (-(thetaAt θ j + σ ^ 2 / thetaAt θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v ε n
            (n - (supercriticalCount σ θ + k) + 1) ω)
          atTop (𝓝 (-(2 * σ)))) := by
    have hconj (n : ℕ) :
        (observedHermitianMatrix θ u v ε n ω).map (starRingEnd ℂ) =
          -(observedHermitianMatrix θ u v ε n ω) := by
      ext i j
      simp [observedHermitianMatrix]
    have hchar (n : ℕ) :
        (-(observedHermitianMatrix θ u v ε n ω)).charpoly =
          (observedHermitianMatrix θ u v ε n ω).charpoly := by
      rw [← hconj n, Matrix.charpoly_map]
      have hA := observedHermitian_isHermitian θ u v ε n ω
      rw [hA.charpoly_eq]
      simp [Polynomial.map_prod]
    have htest (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
        (-M).charpoly =
          Polynomial.C ((-1 : ℂ) ^ n) * M.charpoly.comp (-Polynomial.X) := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.charpoly, Matrix.charmatrix]
      change (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - (-M).map Polynomial.C).det =
        Polynomial.C ((-1 : ℂ) ^ n) *
          (Polynomial.compRingHom (-Polynomial.X))
            ((Matrix.diagonal (fun _ : Fin n => Polynomial.X) -
              M.map Polynomial.C).det)
      rw [RingHom.map_det]
      have hleft :
          (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - (-M).map Polynomial.C) =
            Matrix.diagonal (fun _ : Fin n => Polynomial.X) + M.map Polynomial.C := by
        apply Matrix.ext
        intro i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      have hmapped :
          (Polynomial.compRingHom (-Polynomial.X)).mapMatrix
              (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - M.map Polynomial.C) =
            -(Matrix.diagonal (fun _ : Fin n => Polynomial.X) + M.map Polynomial.C) := by
        apply Matrix.ext
        intro i j
        by_cases hij : i = j
        · subst hij
          simp [Polynomial.compRingHom]
          ring
        · simp [hij, Polynomial.compRingHom]
      rw [hleft, hmapped, Matrix.det_neg]
      have hcard : (Fintype.card (Fin n)) = n := Fintype.card_fin n
      have hcone : Polynomial.C ((-1 : ℂ) ^ n) = (-1 : Polynomial ℂ) ^ n := by
        simp
      rw [hcard, hcone]
      have hsq : ((-1 : Polynomial ℂ) ^ n) * ((-1 : Polynomial ℂ) ^ n) = 1 := by
        rw [← pow_add]
        have hn : n + n = 2 * n := by omega
        rw [hn, pow_mul]
        norm_num
      rw [← mul_assoc, hsq, one_mul]
    have hroots_neg (n : ℕ) :
        (observedHermitianMatrix θ u v ε n ω).charpoly.roots =
          Multiset.map (fun x : ℂ => -x)
            (observedHermitianMatrix θ u v ε n ω).charpoly.roots := by
      let A := observedHermitianMatrix θ u v ε n ω
      let p := A.charpoly
      let s := p.roots
      have hA := observedHermitian_isHermitian θ u v ε n ω
      have hsplit : p.Splits := hA.splits_charpoly
      have hmonic : p.Monic := Matrix.charpoly_monic A
      have hp : p = Polynomial.C ((-1 : ℂ) ^ n) * p.comp (-Polynomial.X) :=
        (hchar n).symm.trans (htest n A)
      have hp_eq : p = (s.map (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod :=
        hsplit.eq_prod_roots_of_monic hmonic
      have hscard : s.card = n := by
        calc
          s.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
          _ = Fintype.card (Fin n) := Matrix.charpoly_natDegree_eq_dim A
          _ = n := Fintype.card_fin n
      have hcomp : p.comp (-Polynomial.X) =
          (s.map (fun a : ℂ => -(Polynomial.X - Polynomial.C (-a)))).prod := by
        rw [hp_eq]
        change (Polynomial.compRingHom (-Polynomial.X))
          ((s.map (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod) = _
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro a _
        simp [Function.comp_def, Polynomial.compRingHom]
        ring
      let t : Multiset (Polynomial ℂ) :=
        s.map (fun a : ℂ => Polynomial.X - Polynomial.C (-a))
      have hcomp2 : p.comp (-Polynomial.X) = (-1 : Polynomial ℂ) ^ s.card * t.prod := by
        rw [hcomp]
        change (s.map (fun a : ℂ => -(Polynomial.X - Polynomial.C (-a)))).prod =
          (-1 : Polynomial ℂ) ^ s.card * t.prod
        rw [show s.map (fun a : ℂ => -(Polynomial.X - Polynomial.C (-a))) =
            (s.map (fun a : ℂ => Polynomial.X - Polynomial.C (-a))).map Neg.neg by
              rw [Multiset.map_map]
              rfl]
        rw [Multiset.prod_map_neg]
        simp [t]
      have hp_prod : p = t.prod := by
        rw [hp, hcomp2, ← hscard]
        have hC : Polynomial.C ((-1 : ℂ) ^ s.card) =
            (-1 : Polynomial ℂ) ^ s.card := by simp
        rw [hC]
        have hsq : ((-1 : Polynomial ℂ) ^ s.card) *
            ((-1 : Polynomial ℂ) ^ s.card) = 1 := by
          rw [← pow_add]
          have hss : s.card + s.card = 2 * s.card := by omega
          rw [hss, pow_mul]
          norm_num
        rw [← mul_assoc, hsq, one_mul]
      calc
        (observedHermitianMatrix θ u v ε n ω).charpoly.roots = p.roots := rfl
        _ = t.prod.roots := by rw [hp_prod]
        _ = s.map (fun x : ℂ => -x) := by
          rw [show t = (s.map (fun x : ℂ => -x)).map
              (fun a : ℂ => Polynomial.X - Polynomial.C a) by
            simp [t, Multiset.map_map, Function.comp_def]]
          rw [Polynomial.roots_multiset_prod_X_sub_C]
        _ = Multiset.map (fun x : ℂ => -x)
              (observedHermitianMatrix θ u v ε n ω).charpoly.roots := rfl
    have heig_neg (n : ℕ) :
        ∀ k : Fin (Fintype.card (Fin n)),
          (observedHermitian_isHermitian θ u v ε n ω).eigenvalues₀ k =
            -(observedHermitian_isHermitian θ u v ε n ω).eigenvalues₀ k.rev := by
      intro k
      let A := observedHermitianMatrix θ u v ε n ω
      let hA := observedHermitian_isHermitian θ u v ε n ω
      let e := hA.eigenvalues₀
      let sE : Multiset ℝ := Multiset.map e Finset.univ.val
      have hrootA : A.charpoly.roots = Multiset.map (fun x : ℝ => (x : ℂ)) sE := by
        have h := Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hA
        simpa [sE, e, Function.comp_def] using h
      have hE : sE = Multiset.map (fun x : ℝ => -x) sE := by
        apply Multiset.map_injective Complex.ofReal_injective
        calc
          Multiset.map Complex.ofReal sE = A.charpoly.roots := hrootA.symm
          _ = Multiset.map (fun z : ℂ => -z) A.charpoly.roots := hroots_neg n
          _ = Multiset.map (fun z : ℂ => -z)
                (Multiset.map Complex.ofReal sE) := by rw [hrootA]
          _ = Multiset.map Complex.ofReal (Multiset.map (fun x : ℝ => -x) sE) := by
            simp [Multiset.map_map, Function.comp_def]
      let l : List ℝ := List.ofFn e
      have hl_sorted : l.SortedGE := by
        exact List.sortedGE_ofFn_iff.mpr (Matrix.IsHermitian.eigenvalues₀_antitone hA)
      let g : Fin (Fintype.card (Fin n)) → ℝ := fun i => -e i.rev
      have hg_anti : Antitone g := by
        intro a b hab
        have hrev : b.rev ≤ a.rev := by
          apply Fin.le_def.mpr
          simp only [Fin.val_rev]
          have habv : (a : ℕ) ≤ (b : ℕ) := Fin.le_def.mp hab
          omega
        have hanti := Matrix.IsHermitian.eigenvalues₀_antitone hA
        exact neg_le_neg (hanti hrev)
      have hofFn_g : List.ofFn g = l.reverse.map (fun x : ℝ => -x) := by
        apply List.ext_getElem
        · simp [l, g]
        · intro i hi₁ hi₂
          simp only [l, g, List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
            List.length_map, List.length_ofFn]
          apply congrArg Neg.neg
          apply congrArg e
          apply Fin.ext
          simp [Fin.val_rev]
          omega
      have hlsE : (l : Multiset ℝ) = sE := by
        simp [l, sE, List.ofFn]
      have hperm : l.Perm (l.reverse.map (fun x : ℝ => -x)) := by
        rw [← Multiset.coe_eq_coe]
        calc
          (l : Multiset ℝ) = sE := hlsE
          _ = Multiset.map (fun x : ℝ => -x) sE := hE
          _ = Multiset.map (fun x : ℝ => -x) (l : Multiset ℝ) := by rw [hlsE]
          _ = ((l.reverse.map (fun x : ℝ => -x) : List ℝ) : Multiset ℝ) := by
            simp [List.reverse_perm]
      have hl2_sorted : (l.reverse.map (fun x : ℝ => -x)).SortedGE := by
        rw [← hofFn_g]
        exact List.sortedGE_ofFn_iff.mpr hg_anti
      have hlist_eq : l = List.ofFn g := by
        rw [hofFn_g]
        exact List.Perm.eq_of_sortedGE hl_sorted hl2_sorted hperm
      have hfun_eq : e = g := List.ofFn_injective hlist_eq
      simpa [g] using congrFun hfun_eq k
    have hsym (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
        matrixEigenvalueProcess θ u v ε n (n - j + 1) ω =
          -matrixEigenvalueProcess θ u v ε n j ω := by
      have hA := observedHermitian_isHermitian θ u v ε n ω
      have hq1 : 1 ≤ n - j + 1 ∧ n - j + 1 ≤ n := by omega
      have hq2 : 1 ≤ j ∧ j ≤ n := ⟨hj1, hjn⟩
      unfold matrixEigenvalueProcess jthEigenvalue descendingEigenvalues
      simp only [dif_pos hq1, dif_pos hq2]
      let k : Fin (Fintype.card (Fin n)) :=
        Fin.cast (Fintype.card_fin n).symm ⟨j - 1, by omega⟩
      have hrev :
          Fin.cast (Fintype.card_fin n).symm ⟨n - j + 1 - 1, by omega⟩ = k.rev := by
        apply Fin.ext
        simp [k, Fin.val_rev]
        omega
      rw [hrev]
      simpa using (congrArg Neg.neg (heig_neg n k)).symm
    constructor
    · intro j hj1 hjm
      have hpos := hω.1 j hj1 hjm
      have hneg := hpos.neg
      have heq : (fun n => -matrixEigenvalueProcess θ u v ε n j ω) =ᶠ[atTop]
          (fun n => matrixEigenvalueProcess θ u v ε n (n - j + 1) ω) := by
        filter_upwards [Filter.eventually_atTop.mpr ⟨j, fun n hn => hn⟩] with n hn
        exact (hsym n j hj1 hn).symm
      exact hneg.congr' heq
    · intro k hk
      have hpos := hω.2 k hk
      have hneg := hpos.neg
      have heq : (fun n => -matrixEigenvalueProcess θ u v ε n
            (supercriticalCount σ θ + k) ω) =ᶠ[atTop]
          (fun n => matrixEigenvalueProcess θ u v ε n
            (n - (supercriticalCount σ θ + k) + 1) ω) := by
        filter_upwards [Filter.eventually_atTop.mpr
          ⟨supercriticalCount σ θ + k, fun n hn => hn⟩] with n hn
        exact (hsym n (supercriticalCount σ θ + k) (by omega) hn).symm
      exact hneg.congr' heq
  exact ⟨hω.1, hω.2, hsym_all.1, hsym_all.2⟩
  /- @proof-region region.root.bde22732d156 end -/

end Statlib.Imported

