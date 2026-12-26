import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3571193199_e77ad771_e1f38c08

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem measurable_selected_eigenblock_12168a5f : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA_sym : ∀ ω : Ω, (A ω).IsHermitian)
    (hA_meas : ∀ i j : Fin n, Measurable fun ω : Ω => A ω i j),
    ∃ U : Ω → Matrix (Fin n) (Fin r) ℝ,
      (∀ (i : Fin n) (k : Fin r), Measurable fun ω : Ω => U ω i k) ∧
      ∀ ω : Ω,
        (U ω).transpose * U ω = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        A ω * U ω =
          U ω * eigenBlockDiag (sortedEigenvalues (A ω) (hA_sym ω)) hsr := by
  /- @proof-region region.target-node.session.ce2daa02fa8d227a begin -/
  intro Ω _ n r s hr hsr A hA_sym hA_meas
  classical
  let ι := Fin n × Fin n
  let X := {B : Matrix (Fin n) (Fin n) ℝ // B.IsHermitian}
  let matOfFlat : (ι → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  let diagVals : Matrix (Fin n) (Fin n) ℝ → (ι → ℝ) → Fin n → ℝ :=
    fun B v k => ((matOfFlat v).transpose * B * matOfFlat v) k k
  let S : Set (X × (ι → ℝ)) :=
    {p | let V := matOfFlat p.2
      V.transpose * V = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      p.1.1 * V = V * Matrix.diagonal (diagVals p.1.1 p.2) ∧
      Antitone (diagVals p.1.1 p.2)}
  have hA_mat_meas : Measurable A := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hA_meas i j
  have hXmeas : Measurable fun ω : Ω => (⟨A ω, hA_sym ω⟩ : X) := by
    exact hA_mat_meas.subtype_mk (p := fun B : Matrix (Fin n) (Fin n) ℝ => B.IsHermitian) (h := hA_sym)
  have hS_closed : IsClosed S := by
    have hB_cont : Continuous fun p : X × (ι → ℝ) => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hV_cont : Continuous fun p : X × (ι → ℝ) => matOfFlat p.2 := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply (i, j)).comp continuous_snd
    have hVt_cont : Continuous fun p : X × (ι → ℝ) => (matOfFlat p.2).transpose := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply (j, i)).comp continuous_snd
    have hDiagEntry_cont : ∀ k : Fin n,
        Continuous fun p : X × (ι → ℝ) => diagVals p.1.1 p.2 k := by
      intro k
      have hMat_cont : Continuous fun p : X × (ι → ℝ) =>
          (matOfFlat p.2).transpose * p.1.1 * matOfFlat p.2 :=
        (hVt_cont.matrix_mul hB_cont).matrix_mul hV_cont
      exact ((continuous_apply k).comp (continuous_apply k)).comp hMat_cont
    have hDiagMat_cont : Continuous fun p : X × (ι → ℝ) =>
        Matrix.diagonal (diagVals p.1.1 p.2) := by
      apply continuous_matrix
      intro i j
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · exact hDiagEntry_cont i
      · exact continuous_const
    have h1 : IsClosed {p : X × (ι → ℝ) |
        (matOfFlat p.2).transpose * matOfFlat p.2 = (1 : Matrix (Fin n) (Fin n) ℝ)} :=
      isClosed_eq (hVt_cont.matrix_mul hV_cont) continuous_const
    have h2 : IsClosed {p : X × (ι → ℝ) |
        p.1.1 * matOfFlat p.2 = matOfFlat p.2 * Matrix.diagonal (diagVals p.1.1 p.2)} :=
      isClosed_eq (hB_cont.matrix_mul hV_cont) (hV_cont.matrix_mul hDiagMat_cont)
    have h3 : IsClosed {p : X × (ι → ℝ) | Antitone fun k => diagVals p.1.1 p.2 k} := by
      have hset : {p : X × (ι → ℝ) | Antitone fun k => diagVals p.1.1 p.2 k} =
          ⋂ i : Fin n, ⋂ j : Fin n,
            {p : X × (ι → ℝ) | i ≤ j → diagVals p.1.1 p.2 j ≤ diagVals p.1.1 p.2 i} := by
        ext p
        simp [Antitone]
      rw [hset]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      by_cases hij : i ≤ j
      · have hsub : {p : X × (ι → ℝ) |
            i ≤ j → diagVals p.1.1 p.2 j ≤ diagVals p.1.1 p.2 i} =
            {p : X × (ι → ℝ) | diagVals p.1.1 p.2 j ≤ diagVals p.1.1 p.2 i} := by
          ext p
          simp [hij]
        rw [hsub]
        exact isClosed_le (hDiagEntry_cont j) (hDiagEntry_cont i)
      · have hsub : {p : X × (ι → ℝ) |
            i ≤ j → diagVals p.1.1 p.2 j ≤ diagVals p.1.1 p.2 i} = Set.univ := by
          ext p
          simp [hij]
        rw [hsub]
        exact isClosed_univ
    exact (by simpa [S] using h1.inter (h2.inter h3))
  have hS_nonempty : ∀ x : X, ({y : ι → ℝ | (x, y) ∈ S}).Nonempty := by
    rintro ⟨B, hB⟩
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      sortedEigenvectorBasis B hB
    let y : ι → ℝ := fun q => (e q.2).ofLp q.1
    have horthV : (matOfFlat y).transpose * matOfFlat y =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      apply Matrix.ext
      intro k l
      have hinner_eq : inner ℝ (e k) (e l) =
          ∑ i : Fin n, (e k).ofLp i * (e l).ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_comm]
      have hit := (orthonormal_iff_ite.mp e.orthonormal) k l
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply,
        matOfFlat, Matrix.of_apply, y]
      rw [← hinner_eq]
      exact hit
    have heig_col : ∀ k : Fin n,
        B.mulVec (e k).ofLp =
          sortedEigenvalues B hB k • (e k).ofLp := by
      intro k
      have hk := hB.mulVec_eigenvectorBasis (eigenOrderPerm B hB k)
      simpa [e, sortedEigenvectorBasis, OrthonormalBasis.reindex_apply,
        sortedEigenvalues] using hk
    have hBeig : B * matOfFlat y =
        matOfFlat y * Matrix.diagonal (sortedEigenvalues B hB) := by
      apply Matrix.ext
      intro i k
      have hcol := congrArg (fun v : Fin n → ℝ => v i) (heig_col k)
      have hleft : (B * matOfFlat y) i k =
          (B.mulVec (e k).ofLp) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, matOfFlat, y]
      have hright : (matOfFlat y * Matrix.diagonal (sortedEigenvalues B hB)) i k =
          sortedEigenvalues B hB k * (e k).ofLp i := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply, matOfFlat, y]
        ring
      rw [hleft, hright]
      simpa [PiLp.smul_apply] using hcol
    have hdiagEq : diagVals B y = sortedEigenvalues B hB := by
      funext k
      have hmat : (matOfFlat y).transpose * B * matOfFlat y =
          Matrix.diagonal (sortedEigenvalues B hB) := by
        rw [Matrix.mul_assoc, hBeig, ← Matrix.mul_assoc, horthV, Matrix.one_mul]
      have hkk := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k k) hmat
      simpa [diagVals, Matrix.diagonal_apply] using hkk
    have hantisorted : Antitone (sortedEigenvalues B hB) := by
      intro i j hij
      have hmono := Tuple.monotone_sort (fun t : Fin n => -hB.eigenvalues t) hij
      exact neg_le_neg_iff.mp hmono
    refine ⟨y, ?_⟩
    change ((⟨B, hB⟩ : X), y) ∈ S
    dsimp [S]
    exact ⟨horthV, by simpa [hdiagEq] using hBeig, by simpa [hdiagEq] using hantisorted⟩
  have hdiag_sorted : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
      (y : ι → ℝ),
      (matOfFlat y).transpose * matOfFlat y = (1 : Matrix (Fin n) (Fin n) ℝ) →
      B * matOfFlat y = matOfFlat y * Matrix.diagonal (diagVals B y) →
      Antitone (diagVals B y) →
      diagVals B y = sortedEigenvalues B hB := by
    intro B hB y horth hBeig hanti
    let V : Matrix (Fin n) (Fin n) ℝ := matOfFlat y
    let d : Fin n → ℝ := diagVals B y
    have hVright : V * V.transpose = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      exact mul_eq_one_comm.mp horth
    have hB_eq : B = V * Matrix.diagonal d * V.transpose := by
      calc
        B = B * 1 := by rw [Matrix.mul_one]
        _ = B * (V * V.transpose) := by rw [hVright]
        _ = (B * V) * V.transpose := by rw [Matrix.mul_assoc]
        _ = (V * Matrix.diagonal d) * V.transpose := by rw [hBeig]
    have hchar : B.charpoly = (Matrix.diagonal d).charpoly := by
      calc
        B.charpoly = (V * Matrix.diagonal d * V.transpose).charpoly := by rw [hB_eq]
        _ = (V.transpose * (V * Matrix.diagonal d)).charpoly :=
          Matrix.charpoly_mul_comm (V * Matrix.diagonal d) V.transpose
        _ = ((V.transpose * V) * Matrix.diagonal d).charpoly := by
          rw [← Matrix.mul_assoc]
        _ = ((1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d).charpoly := by
          rw [horth]
        _ = (Matrix.diagonal d).charpoly := by rw [Matrix.one_mul]
    have hroots_diag : (Matrix.diagonal d).charpoly.roots =
        Multiset.map d Finset.univ.val := by
      rw [Matrix.charpoly_diagonal]
      simpa [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
        (Polynomial.roots_multiset_prod_X_sub_C (R := ℝ)
          (Multiset.map d Finset.univ.val))
    have hmult : Multiset.map hB.eigenvalues Finset.univ.val =
        Multiset.map d Finset.univ.val := by
      have hroot := congrArg Polynomial.roots hchar
      rw [hB.roots_charpoly_eq_eigenvalues, hroots_diag] at hroot
      simpa using hroot
    have hmono_negd : Monotone fun i => -d i := by
      intro i j hij
      exact neg_le_neg (hanti hij)
    have hmono_negsorted : Monotone fun i => -sortedEigenvalues B hB i := by
      intro i j hij
      have h := Tuple.monotone_sort (fun t : Fin n => -hB.eigenvalues t) hij
      simpa [Function.comp_def, sortedEigenvalues, eigenOrderPerm] using h
    have hperm_val : Multiset.map (eigenOrderPerm B hB) Finset.univ.val =
        Finset.univ.val := by
      have hmap : Finset.univ.map (eigenOrderPerm B hB).toEmbedding = Finset.univ := by
        ext x
        simp
      have hval := congrArg Finset.val hmap
      simpa [Finset.map] using hval
    have hperm_neg : Multiset.map
          (fun i => -hB.eigenvalues (eigenOrderPerm B hB i)) Finset.univ.val =
        Multiset.map (fun i => -hB.eigenvalues i) Finset.univ.val := by
      calc
        Multiset.map (fun i => -hB.eigenvalues (eigenOrderPerm B hB i))
            Finset.univ.val =
          Multiset.map (fun j => -hB.eigenvalues j)
            (Multiset.map (eigenOrderPerm B hB) Finset.univ.val) := by
              exact (by
                simpa [Function.comp_def] using
                  (Multiset.map_map (s := Finset.univ.val)
                    (f := fun i => eigenOrderPerm B hB i)
                    (g := fun j => -hB.eigenvalues j)).symm)
        _ = Multiset.map (fun i => -hB.eigenvalues i) Finset.univ.val := by
              rw [hperm_val]
    have hmult_neg : Multiset.map (fun i => -hB.eigenvalues i) Finset.univ.val =
        Multiset.map (fun i => -d i) Finset.univ.val := by
      have h := congrArg (Multiset.map (fun x : ℝ => -x)) hmult
      simpa [Multiset.map_map, Function.comp_def] using h
    have hmult_neg_sorted : Multiset.map
          (fun i => -sortedEigenvalues B hB i) Finset.univ.val =
        Multiset.map (fun i => -d i) Finset.univ.val := by
      rw [show (fun i => -sortedEigenvalues B hB i) =
        (fun i => -hB.eigenvalues (eigenOrderPerm B hB i)) by
          funext i
          rfl]
      rw [hperm_neg, hmult_neg]
    have sorted_of_mono : ∀ (f : Fin n → ℝ), Monotone f →
        (List.ofFn f).Pairwise (· ≤ ·) := by
      intro f hf
      rw [List.pairwise_iff_get]
      intro i j hij
      have hi : i.1 < n := by simpa using i.2
      have hj : j.1 < n := by simpa using j.2
      have hle : (⟨i.1, hi⟩ : Fin n) ≤ ⟨j.1, hj⟩ := le_of_lt hij
      have hmono := hf hle
      simpa [List.getElem_ofFn] using hmono
    have hlist_perm : (List.ofFn fun i => -d i).Perm
        (List.ofFn fun i => -sortedEigenvalues B hB i) := by
      apply Multiset.coe_eq_coe.mp
      simpa using hmult_neg_sorted.symm
    have hlist_eq : (List.ofFn fun i => -d i) =
        (List.ofFn fun i => -sortedEigenvalues B hB i) :=
      List.Perm.eq_of_sorted
        (fun a b _ _ hab hba => le_antisymm hab hba)
        (sorted_of_mono _ hmono_negd)
        (sorted_of_mono _ hmono_negsorted) hlist_perm
    have hfun_neg : (fun i => -d i) =
        (fun i => -sortedEigenvalues B hB i) := List.ofFn_inj.mp hlist_eq
    funext i
    exact neg_injective (congrFun hfun_neg i)
  have hS_compact : ∀ x : X, IsCompact {y : ι → ℝ | (x, y) ∈ S} := by
    intro x
    let K : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed_sec : IsClosed {y : ι → ℝ | (x, y) ∈ S} :=
      hS_closed.preimage (by fun_prop)
    refine hK.of_isClosed_subset hclosed_sec ?_
    intro y hy q _
    have hp : (x, y) ∈ S := hy
    simp only [S, Set.mem_setOf_eq] at hp
    have horth : (matOfFlat y).transpose * matOfFlat y =
        (1 : Matrix (Fin n) (Fin n) ℝ) := hp.1
    let i : Fin n := q.1
    let j : Fin n := q.2
    have hsum : ∑ i' : Fin n, (y (i', j)) ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) horth
      simpa [Matrix.mul_apply, Matrix.transpose_apply, matOfFlat, pow_two] using h
    have hnonneg : ∀ i' ∈ Finset.univ, 0 ≤ (y (i', j)) ^ 2 := by
      intro i' _
      exact sq_nonneg _
    have hsingle : (y (i, j)) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum hnonneg (Finset.mem_univ i)
    have hlow : (-1 : ℝ) ≤ y (i, j) := by
      nlinarith [sq_nonneg (y (i, j) + 1)]
    have hhigh : y (i, j) ≤ (1 : ℝ) := by
      nlinarith [sq_nonneg (y (i, j) - 1)]
    exact ⟨hlow, hhigh⟩
  obtain ⟨f, hf_meas, hfS⟩ :=
    measurable_selection_closed_compact_sections_e77ad771 S hS_closed hS_nonempty hS_compact
  let idx : Fin r → Fin n := fun k =>
    ⟨s + k.1, by have hk := k.2; omega⟩
  let U : Ω → Matrix (Fin n) (Fin r) ℝ := fun ω =>
    Matrix.of fun i k => f ⟨A ω, hA_sym ω⟩ (i, idx k)
  refine ⟨U, ?_, ?_⟩
  · intro i k
    dsimp [U]
    exact (measurable_pi_apply (i, ⟨s + k.1, by have hk := k.2; omega⟩)).comp
      (hf_meas.comp hXmeas)
  · intro ω
    let x : X := ⟨A ω, hA_sym ω⟩
    let y : ι → ℝ := f x
    let V : Matrix (Fin n) (Fin n) ℝ := matOfFlat y
    have hmem := hfS x
    have hmem' : V.transpose * V = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        A ω * V = V * Matrix.diagonal (diagVals (A ω) y) ∧
        Antitone (diagVals (A ω) y) := by
      simpa [x, y, V, S] using hmem
    obtain ⟨horth, hBeig, hanti⟩ := hmem'
    have hdiag := hdiag_sorted (A ω) (hA_sym ω) y horth hBeig hanti
    constructor
    · apply Matrix.ext
      intro k l
      have hidx_iff : idx k = idx l ↔ k = l := by
        constructor
        · intro h
          apply Fin.ext
          have hval := congrArg Fin.val h
          dsimp [idx] at hval
          omega
        · intro h
          subst h
          rfl
      have hVentry : ∑ i : Fin n, V i (idx k) * V i (idx l) =
          (if idx k = idx l then (1 : ℝ) else 0) := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (idx k) (idx l)) horth
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      change ∑ i : Fin n, V i (idx k) * V i (idx l) =
        (if k = l then (1 : ℝ) else 0)
      rw [hVentry]
      simp [hidx_iff]
    · apply Matrix.ext
      intro i k
      rw [hdiag] at hBeig
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i (idx k)) hBeig
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, eigenBlockDiag,
        U, idx, y, V, matOfFlat] using h
  /- @proof-region region.target-node.session.ce2daa02fa8d227a end -/

end Statlib.Imported

