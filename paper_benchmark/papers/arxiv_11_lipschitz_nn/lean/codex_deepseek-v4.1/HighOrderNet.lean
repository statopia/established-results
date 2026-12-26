import HighOrderSSNP
import PadBalance

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Signed final-layer scaling and spectral-norm bounds -/

namespace Layer

lemma submatrixNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    submatrixNorm (-A) S T = submatrixNorm A S T := by
  unfold submatrixNorm
  have h : (-A).submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) =
      -(A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)) := by
    ext i j
    simp
  rw [h, norm_neg]

lemma admissibleSets_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    admissibleSets (-A) (-b) = admissibleSets A b := by
  classical
  ext S
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
  have hopp : ∀ i j, OppositeRow (-A) (-b) i j ↔ OppositeRow A b i j := by
    intro i j
    constructor
    · rintro ⟨hrow, hb⟩
      constructor
      · ext k
        have hk := congrFun hrow k
        simp only [Matrix.neg_apply, Pi.neg_apply] at hk
        have hk' := congrArg Neg.neg hk
        simpa using hk'
      · simp only [Pi.neg_apply] at hb
        have hb' := congrArg Neg.neg hb
        simpa using hb'
    · rintro ⟨hrow, hb⟩
      constructor
      · ext k
        simp only [Matrix.neg_apply]
        rw [congrFun hrow k]
        simp
      · simp only [Pi.neg_apply]
        rw [hb]
  constructor
  · intro h i hi j hj hij
    intro hA
    exact h i hi j hj hij ((hopp i j).mpr hA)
  · intro h i hi j hj hij
    intro hA
    exact h i hi j hj hij ((hopp i j).mp hA)

lemma layerFactor_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (-A) (-b) prev hprev = layerFactor A b prev hprev := by
  classical
  let vf : Finset ℝ := ((admissibleSets A b).product prev).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  let vneg : Finset ℝ := ((admissibleSets (-A) (-b)).product prev).image
    (fun ST => submatrixNorm (-A) ST.1 ST.2)
  have hvne : vneg.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty (-A) (-b)
    exact ⟨submatrixNorm (-A) S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hvfne : vf.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hv : vneg = vf := by
    apply Finset.ext
    intro x
    simp only [vneg, vf, admissibleSets_neg A b, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      refine ⟨(S, T), hST, ?_⟩
      exact (submatrixNorm_neg A S T).symm
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      refine ⟨(S, T), hST, ?_⟩
      exact submatrixNorm_neg A S T
  calc
    layerFactor (-A) (-b) prev hprev = vneg.sup' hvne _root_.id := rfl
    _ = vf.sup' hvfne _root_.id := sup'_congr_set hv hvne hvfne _root_.id
    _ = layerFactor A b prev hprev := rfl

lemma layerFactor_scale_abs {m n : ℕ} (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (c • A) (c • b) prev hprev = |c| * layerFactor A b prev hprev := by
  by_cases hc : c = 0
  · subst c
    have hA : (0 : ℝ) • A = 0 := by ext i j; simp
    have hb : (0 : ℝ) • b = 0 := by ext i; simp
    rw [hA, hb, abs_zero, zero_mul]
    exact Net.layerFactor_zeroMatrix (0 : Fin m → ℝ) prev hprev
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · have hd : 0 < -c := neg_pos.mpr hneg
      have hnegA : c • A = -((-c) • A) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      have hnegb : c • b = -((-c) • b) := by
        ext i
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      rw [hnegA, hnegb, layerFactor_neg]
      rw [layerFactor_scale (-c) hd A b prev hprev]
      rw [abs_of_neg hneg]
    · rw [layerFactor_scale c hpos A b prev hprev, abs_of_pos hpos]

lemma layerFactor_scaleOutput_abs {m n : ℕ} (c : ℝ) (_hc : c ≠ 0) (L : Layer m n)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (Layer.scaleOutput c L).W (Layer.scaleOutput c L).b prev hprev =
      |c| * layerFactor L.W L.b prev hprev :=
  layerFactor_scale_abs c L.W L.b prev hprev

end Layer

namespace Net

lemma ssnppAux_scaleFinal_le_abs {d : ℕ} (c : ℝ) :
    (net : Net d 1) → (prev : Finset (Finset (Fin d))) → (hprev : prev.Nonempty) →
    Net.ssnppAux (scaleFinal c net) prev hprev ≤ |c| * Net.ssnppAux net prev hprev
  | Net.affine L, prev, hprev => by
      by_cases hc : c = 0
      · subst c
        simp only [scaleFinal, Net.ssnppAux, Layer.scaleOutput, zero_smul]
        rw [Net.layerFactor_zeroMatrix]
        simp
      · simp only [scaleFinal, Net.ssnppAux]
        rw [Layer.layerFactor_scaleOutput_abs c hc L prev hprev]
  | Net.relu L rest, prev, hprev => by
      simp only [scaleFinal, Net.ssnppAux]
      have hfac0 : 0 ≤ layerFactor L.W L.b prev hprev :=
        Layer.layerFactor_nonneg _ _ _ _
      have hrec := ssnppAux_scaleFinal_le_abs c rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      calc
        layerFactor L.W L.b prev hprev *
            Net.ssnppAux (scaleFinal c rest) (admissibleSets L.W L.b)
              (admissibleSets_nonempty L.W L.b)
            ≤ layerFactor L.W L.b prev hprev *
                (|c| * Net.ssnppAux rest (admissibleSets L.W L.b)
                  (admissibleSets_nonempty L.W L.b)) :=
                mul_le_mul_of_nonneg_left hrec hfac0
        _ = |c| * (layerFactor L.W L.b prev hprev *
                Net.ssnppAux rest (admissibleSets L.W L.b)
                  (admissibleSets_nonempty L.W L.b)) := by ring

lemma ssnpp_scaleFinal_le_abs {d : ℕ} (c : ℝ) (net : Net d 1) :
    Net.ssnpp (scaleFinal c net) ≤ |c| * Net.ssnpp net :=
  ssnppAux_scaleFinal_le_abs c net {Finset.univ} (singleton_univ_nonempty d)

end Net

/-! ## Positivity of the split spectral norm from nonvanishing layers -/

namespace Layer

def HasNonzeroEntry {m n : ℕ} (L : Layer m n) : Prop := ∃ i j, L.W i j ≠ 0

lemma admissible_singleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : Admissible A b {i} := by
  intro r hr s hs hne hop
  rw [Finset.mem_singleton] at hr hs
  exact hne (hr.trans hs.symm)

lemma singleton_mem_admissibleSets {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : ({i} : Finset (Fin m)) ∈ admissibleSets A b := by
  classical
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
  exact admissible_singleton A b i

lemma submatrixNorm_pos_of_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m} {j : Fin n} (S : Finset (Fin m)) (T : Finset (Fin n))
    (hi : i ∈ S) (hj : j ∈ T) (hij : A i j ≠ 0) : 0 < submatrixNorm A S T := by
  classical
  unfold submatrixNorm
  apply norm_pos_iff.mpr
  intro hzero
  have hval := congrFun (congrFun hzero ⟨i, hi⟩) ⟨j, hj⟩
  simp at hval
  exact hij hval

lemma layerFactor_pos_of_entry_first {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    0 < layerFactor A b ({Finset.univ} : Finset (Finset (Fin n)))
      (singleton_univ_nonempty n) := by
  classical
  unfold layerFactor
  set cur := admissibleSets A b
  set vals := (cur.product ({Finset.univ} : Finset (Finset (Fin n)))).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := (singleton_univ_nonempty n : ({Finset.univ} : Finset (Finset (Fin n))).Nonempty)
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hmem : submatrixNorm A {i} Finset.univ ∈ vals := by
    refine Finset.mem_image.mpr ⟨({i}, Finset.univ), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨by simpa [cur, admissibleSets] using singleton_mem_admissibleSets A b i, by simp⟩
  have hpos : 0 < submatrixNorm A {i} Finset.univ :=
    submatrixNorm_pos_of_entry A {i} Finset.univ (by simp) (by simp) hij
  exact lt_of_lt_of_le hpos (Finset.le_sup' (s := vals) _root_.id hmem)

lemma layerFactor_pos_of_entry_singletons {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty)
    {i : Fin m} {j : Fin n} (hj : ({j} : Finset (Fin n)) ∈ prev) (hij : A i j ≠ 0) :
    0 < layerFactor A b prev hprev := by
  classical
  unfold layerFactor
  set cur := admissibleSets A b
  set vals := (cur.product prev).image (fun ST => submatrixNorm A ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hmem : submatrixNorm A {i} {j} ∈ vals := by
    refine Finset.mem_image.mpr ⟨({i}, {j}), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨by simpa [cur, admissibleSets] using singleton_mem_admissibleSets A b i, hj⟩
  have hpos : 0 < submatrixNorm A {i} {j} :=
    submatrixNorm_pos_of_entry A {i} {j} (by simp) (by simp) hij
  exact lt_of_lt_of_le hpos (Finset.le_sup' (s := vals) _root_.id hmem)

end Layer

namespace Net

def AllLayersNonzero : {n m : ℕ} → Net n m → Prop
  | _, _, .affine L => L.HasNonzeroEntry
  | _, _, .relu L rest => L.HasNonzeroEntry ∧ AllLayersNonzero rest

lemma ssnppAux_pos_of_singletons {n m : ℕ} :
    (net : Net n m) → (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    (∀ j : Fin n, ({j} : Finset (Fin n)) ∈ prev) →
    AllLayersNonzero net →
    0 < ssnppAux net prev hprev := by
  intro net
  induction net with
  | affine L =>
      intro prev hprev hsing hL
      obtain ⟨i, j, hij⟩ := hL
      exact Layer.layerFactor_pos_of_entry_singletons L.W L.b prev hprev (hsing j) hij
  | relu L rest ih =>
      intro prev hprev hsing hL
      obtain ⟨i, j, hij⟩ := hL.1
      have h1 : 0 < layerFactor L.W L.b prev hprev :=
        Layer.layerFactor_pos_of_entry_singletons L.W L.b prev hprev (hsing j) hij
      have h2 : 0 < ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        ih (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
          (fun k => Layer.singleton_mem_admissibleSets L.W L.b k) hL.2
      change 0 < layerFactor L.W L.b prev hprev *
        ssnppAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
      exact mul_pos h1 h2

lemma ssnpp_pos_of_allLayersNonzero {n : ℕ} (net : Net n 1) (_hn : 0 < n)
    (h : AllLayersNonzero net) : 0 < Net.ssnpp net := by
  cases net with
  | affine L =>
      obtain ⟨i, j, hij⟩ := h
      unfold ssnpp
      exact Layer.layerFactor_pos_of_entry_first L.W L.b hij
  | relu L rest =>
      obtain ⟨i, j, hij⟩ := h.1
      have h1 : 0 < layerFactor L.W L.b ({Finset.univ} : Finset (Finset (Fin n)))
          (singleton_univ_nonempty n) :=
        Layer.layerFactor_pos_of_entry_first L.W L.b hij
      have h2 : 0 < ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        ssnppAux_pos_of_singletons rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b)
          (fun k => Layer.singleton_mem_admissibleSets L.W L.b k) h.2
      unfold ssnpp
      change 0 < layerFactor L.W L.b ({Finset.univ} : Finset (Finset (Fin n)))
          (singleton_univ_nonempty n) *
        ssnppAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
      exact mul_pos h1 h2

end Net

namespace ActNet

def AllLayersNonzero : {n m : ℕ} → ActNet n m → Prop
  | _, _, .id _ => True
  | _, _, .relu L rest => L.HasNonzeroEntry ∧ AllLayersNonzero rest

lemma allLayersNonzero_start {n m : ℕ} (A : Layer m n) (hA : A.HasNonzeroEntry) :
    (ActNet.start A).AllLayersNonzero :=
  ⟨hA, trivial⟩

lemma allLayersNonzero_append {n m p : ℕ} :
    (net : ActNet n m) → (A : Layer p m) →
    net.AllLayersNonzero → A.HasNonzeroEntry → (ActNet.append net A).AllLayersNonzero := by
  intro net
  induction net with
  | id n => intro A _ hA; exact ⟨hA, trivial⟩
  | relu L rest ih => intro A hnet hA; exact ⟨hnet.1, ih A hnet.2 hA⟩

lemma allLayersNonzero_comp {n m k : ℕ} :
    (a : ActNet n m) → (b : ActNet m k) →
    a.AllLayersNonzero → b.AllLayersNonzero → (ActNet.comp a b).AllLayersNonzero := by
  intro a
  induction a with
  | id n => intro b _ hb; exact hb
  | relu L rest ih => intro b ha hb; exact ⟨ha.1, ih b ha.2 hb⟩

lemma allLayersNonzero_par {n d m : ℕ} :
    (net : ActNet d m) → 0 < n → net.AllLayersNonzero →
    (ActNet.par n net).AllLayersNonzero := by
  intro net
  induction net with
  | id d => intro _ _; trivial
  | relu L rest ih =>
      intro hn h
      obtain ⟨i, j, hij⟩ := h.1
      constructor
      · refine ⟨finProdFinEquiv (⟨0, hn⟩, i), finProdFinEquiv (⟨0, hn⟩, j), ?_⟩
        rw [parLayer_W_apply]
        simp [hij]
      · exact ih hn h.2

lemma allLayersNonzero_finish {n m p : ℕ} :
    (net : ActNet n m) → (Lout : Layer p m) →
    net.AllLayersNonzero → Lout.HasNonzeroEntry →
    (ActNet.finish net Lout).AllLayersNonzero := by
  intro net
  induction net with
  | id n => intro Lout _ hout; exact hout
  | relu L rest ih => intro Lout hnet hout; exact ⟨hnet.1, ih Lout hnet.2 hout⟩

end ActNet

end LipschitzNN
