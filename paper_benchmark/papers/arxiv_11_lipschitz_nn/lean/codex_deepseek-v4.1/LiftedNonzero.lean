import ScannerLift
import HighOrderAcc

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Nonzero-entry certificates for indexed layers and scanner networks -/

namespace ILayer

def HasNonzeroEntry {α β : Type} (L : ILayer α β) : Prop :=
  ∃ i j, L.W i j ≠ 0

def FullColumn {α β : Type} (L : ILayer α β) : Prop :=
  ∀ j : α, ∃ i : β, L.W i j ≠ 0

lemma fullColumn_hasNonzero {α β : Type} [Nonempty α] (L : ILayer α β) (h : L.FullColumn) :
    L.HasNonzeroEntry := by
  obtain ⟨j⟩ := (inferInstance : Nonempty α)
  obtain ⟨i, hi⟩ := h j
  exact ⟨i, j, hi⟩

lemma id_fullColumn {α : Type} [Fintype α] [DecidableEq α] : (ILayer.id α).FullColumn := by
  intro j
  refine ⟨j, ?_⟩
  simp [ILayer.id]

lemma id_hasNonzero {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    (ILayer.id α).HasNonzeroEntry :=
  fullColumn_hasNonzero (ILayer.id α) (id_fullColumn (α := α))

lemma perm_fullColumn {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (ILayer.perm e).FullColumn := by
  intro j
  refine ⟨e j, ?_⟩
  simp [ILayer.perm]

lemma perm_hasNonzero {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) [Nonempty α] :
    (ILayer.perm e).HasNonzeroEntry :=
  fullColumn_hasNonzero (ILayer.perm e) (perm_fullColumn e)

lemma comp_perm_hasNonzero {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    (L : ILayer α β) (e : γ ≃ α) (hL : L.HasNonzeroEntry) :
    (ILayer.comp L (ILayer.perm e)).HasNonzeroEntry := by
  obtain ⟨i, a, hia⟩ := hL
  refine ⟨i, e.symm a, ?_⟩
  simp only [ILayer.comp, Matrix.mul_apply, ILayer.perm, Matrix.of_apply]
  simp [e.apply_symm_apply, hia]

lemma comp_perm_fullColumn {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    (L : ILayer α β) (e : γ ≃ α) (hL : L.FullColumn) :
    (ILayer.comp L (ILayer.perm e)).FullColumn := by
  intro j
  obtain ⟨i, hi⟩ := hL (e j)
  refine ⟨i, ?_⟩
  simp only [ILayer.comp, Matrix.mul_apply, ILayer.perm, Matrix.of_apply]
  simp [hi]

lemma toFinLayer_hasNonzero {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β)
    (hL : L.HasNonzeroEntry) :
    (L.toFinLayer eα eβ).HasNonzeroEntry := by
  obtain ⟨i, j, hij⟩ := hL
  refine ⟨eβ i, eα j, ?_⟩
  simpa [ILayer.toFinLayer] using hij

end ILayer

namespace IActNet

def AllLayersNonzero : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → Prop
  | _, _, _, _, .id _ _ => True
  | _, _, _, _, .relu _ _ _ L rest => L.HasNonzeroEntry ∧ AllLayersNonzero rest

def FirstFullColumn : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → Prop
  | _, _, _, _, .id _ _ => True
  | _, _, _, _, .relu _ _ _ L _ => L.FullColumn

lemma comp_allLayersNonzero {α β γ : Type}
    {iα : Fintype α} {iβ : Fintype β} {iγ : Fintype γ}
    (a : IActNet α iα β iβ) (b : IActNet β iβ γ iγ)
    (ha : a.AllLayersNonzero) (hb : b.AllLayersNonzero) :
    (IActNet.comp a b).AllLayersNonzero := by
  induction a with
  | id => simpa [IActNet.comp] using hb
  | relu iα₁ iμ iβ₁ L rest ih =>
      simp only [IActNet.comp, AllLayersNonzero]
      exact ⟨ha.1, ih b ha.2 hb⟩

lemma toNetWith_allLayersNonzero :
    {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (ρ : Type) → (iρ : Fintype ρ) → (net : IActNet α iα β iβ) →
    (Lout : ILayer β ρ) → net.AllLayersNonzero → Lout.HasNonzeroEntry →
    Net.AllLayersNonzero (toNetWith ρ iρ net Lout) := by
  intro α iα β iβ ρ iρ net
  induction net with
  | id α iα =>
      intro Lout hnet hLout
      letI : Fintype α := iα
      letI : Fintype ρ := iρ
      simp only [toNetWith, Net.AllLayersNonzero]
      exact ILayer.toFinLayer_hasNonzero _ _ Lout hLout
  | relu iα₁ iμ iβ₁ L rest ih =>
      intro Lout hnet hLout
      letI := iα₁
      letI := iμ
      letI := iβ₁
      letI := iρ
      simp only [toNetWith, Net.AllLayersNonzero]
      exact ⟨ILayer.toFinLayer_hasNonzero _ _ L hnet.1, ih Lout hnet.2 hLout⟩

lemma toNet_allLayersNonzero {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    (net : IActNet α iα β iβ) [Nonempty β]
    (h : net.AllLayersNonzero) : Net.AllLayersNonzero net.toNet := by
  classical
  letI : Fintype β := iβ
  have hβ : Fintype.card β > 0 := Fintype.card_pos_iff.mpr inferInstance
  have hid : (ILayer.id β).HasNonzeroEntry := by
    obtain ⟨b⟩ := (inferInstance : Nonempty β)
    refine ⟨b, b, ?_⟩
    simp [ILayer.id]
  simpa [IActNet.toNet] using
    toNetWith_allLayersNonzero β iβ net (ILayer.id β) h hid

end IActNet

namespace IActBlock

def AllLayersNonzero {α μ : Type} [iα : Fintype α] [iμ : Fintype μ]
    (B : IActBlock α μ α) : Prop :=
  B.hidden.AllLayersNonzero

def FirstFullColumn {α μ : Type} [iα : Fintype α] [iμ : Fintype μ]
    (B : IActBlock α μ α) : Prop :=
  B.hidden.FirstFullColumn

def OutputColumnSingleton {α μ : Type} [iα : Fintype α] [iμ : Fintype μ] [DecidableEq α]
    (B : IActBlock α μ α) : Prop :=
  ∃ u : α, ∃ h : μ, ∃ c : ℝ, c ≠ 0 ∧
    ∀ v : α, B.out.W v h = if v = u then c else 0

end IActBlock

/-! ## Concrete indexed gadget layers -/

lemma invSqrtTwo_ne_zero : invSqrtTwo ≠ 0 := by
  intro h
  have hsq := invSqrtTwo_sq
  rw [h] at hsq
  norm_num at hsq

lemma iMaxMinLayer1_fullColumn (α : Type) :
    (iMaxMinLayer1 α).FullColumn := by
  intro j
  rcases j with u | j
  · refine ⟨Sum.inl (0 : Fin 4), ?_⟩
    simp [iMaxMinLayer1, invSqrtTwo_ne_zero]
  · rcases j with u | a
    · refine ⟨Sum.inl (0 : Fin 4), ?_⟩
      simp [iMaxMinLayer1, invSqrtTwo_ne_zero]
    · refine ⟨Sum.inr a, ?_⟩
      simp [iMaxMinLayer1]

lemma iMaxMinLayer1_hasNonzero (α : Type) [Nonempty (MaxMid α)] :
    (iMaxMinLayer1 α).HasNonzeroEntry :=
  ILayer.fullColumn_hasNonzero _ (iMaxMinLayer1_fullColumn α)

lemma iMaxMinLayer2_hasNonzero (rho : ℝ) (α : Type) [Nonempty (TwoState α)] :
    (iMaxMinLayer2 rho α).HasNonzeroEntry := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (TwoState α))
  rcases u with u | a
  · refine ⟨Sum.inl (), Sum.inl (0 : Fin 4), ?_⟩
    simp [iMaxMinLayer2, invSqrtTwo_ne_zero]
  · refine ⟨Sum.inr a, Sum.inr a, ?_⟩
    simp [iMaxMinLayer2]

lemma iMaxMinLayer2_outputColumnSingleton (rho : ℝ) (α : Type)
    [Fintype α] [DecidableEq α] :
    ∃ u : TwoState α, ∃ h : MaxHidden α, ∃ c : ℝ, c ≠ 0 ∧
      ∀ v : TwoState α, (iMaxMinLayer2 rho α).W v h = if v = u then c else 0 := by
  refine ⟨Sum.inl (), Sum.inl (0 : Fin 4), invSqrtTwo, invSqrtTwo_ne_zero, ?_⟩
  intro v
  rcases v with u | a
  · cases u
    simp [iMaxMinLayer2]
  · simp [iMaxMinLayer2]

lemma tentL1_fullColumn (c t : ℝ) (α : Type) [DecidableEq α] :
    (tentL1 c t α).FullColumn := by
  intro j
  rcases j with u | j
  · cases u
    refine ⟨Sum.inl (0 : Fin 4), ?_⟩
    simp [tentL1]
  · rcases j with u | a
    · cases u
      refine ⟨Sum.inl (1 : Fin 4), ?_⟩
      simp [tentL1]
    · refine ⟨Sum.inr a, ?_⟩
      simp [tentL1]

lemma tentL1_hasNonzero (c t : ℝ) (α : Type) [DecidableEq α] :
    (tentL1 c t α).HasNonzeroEntry := by
  refine ⟨Sum.inl (0 : Fin 4), Sum.inl (), ?_⟩
  simp [tentL1]

lemma vecResetL1_fullColumn {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) : (vecResetL1 (α := α) R β).FullColumn := by
  intro j
  rcases j with u | j
  · cases u
    refine ⟨Sum.inl (), ?_⟩
    simp [vecResetL1]
  · rcases j with k | a
    · refine ⟨Sum.inr (Sum.inl k), ?_⟩
      simp [vecResetL1]
    · refine ⟨Sum.inr (Sum.inr (Sum.inr a)), ?_⟩
      simp [vecResetL1]

lemma vecResetL1_hasNonzero {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) : (vecResetL1 (α := α) R β).HasNonzeroEntry := by
  refine ⟨Sum.inl (), Sum.inl (), ?_⟩
  simp [vecResetL1]

lemma maskedL1_fullColumn {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) : (maskedL1 (α := α) c t M β).FullColumn := by
  intro j
  rcases j with u | j
  · cases u
    refine ⟨Sum.inl (0 : Fin 4), ?_⟩
    simp [maskedL1]
  · rcases j with u | j
    · cases u
      refine ⟨Sum.inl (1 : Fin 4), ?_⟩
      simp [maskedL1]
    · rcases j with k | a
      · refine ⟨Sum.inr (Sum.inl k), ?_⟩
        simp [maskedL1]
      · refine ⟨Sum.inr (Sum.inr (Sum.inr a)), ?_⟩
        simp [maskedL1]

lemma maskedL1_hasNonzero {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) : (maskedL1 (α := α) c t M β).HasNonzeroEntry := by
  refine ⟨Sum.inl (0 : Fin 4), Sum.inl (), ?_⟩
  simp [maskedL1]

lemma tentL2_col_zero_single (c h : ℝ) (α : Type) [DecidableEq α] :
    ∀ out : MaxMid (Unit ⊕ α),
      (tentL2 c h α).W out (Sum.inl (0 : Fin 4)) =
        if out = Sum.inl () then 1 else 0 := by
  intro out
  rcases out with u | out
  · cases u
    simp [tentL2]
  · rcases out with u | out
    · cases u
      simp [tentL2]
    · rcases out with u | a
      · cases u
        simp [tentL2]
      · simp [tentL2]

lemma vecResetL2_col_H_single {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) :
    ∀ out : ResetMid ι α,
      (vecResetL2 (α := α) R β).W out (Sum.inl ()) =
        if out = Sum.inl () then 1 else 0 := by
  intro out
  rcases out with u | out
  · cases u
    simp [vecResetL2]
  · rcases out with u | out
    · cases u
      simp [vecResetL2]
    · rcases out with j | a
      · simp [vecResetL2]
      · simp [vecResetL2]

lemma maskedL2_col_zero_single {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c h : ℝ) (M : ι → ℝ) :
    ∀ out : MaskMid ι α,
      (maskedL2 (α := α) c h M).W out (Sum.inl (0 : Fin 4)) =
        if out = Sum.inl () then 1 else 0 := by
  intro out
  rcases out with u | out
  · cases u
    simp [maskedL2]
  · rcases out with u | out
    · cases u
      simp [maskedL2]
    · rcases out with j | out
      · cases j
        simp [maskedL2]
      · rcases out with u | a
        · simp [maskedL2]
        · simp [maskedL2]

lemma iMaxMinLayer1_entry_zero {α : Type} :
    (iMaxMinLayer1 α).W (Sum.inl (0 : Fin 4)) (Sum.inl ()) = invSqrtTwo := by
  simp [iMaxMinLayer1]

lemma tentFusedLayer_hasNonzero (c h : ℝ) (α : Type) [Fintype α] [DecidableEq α] :
    (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α)).HasNonzeroEntry := by
  refine ⟨Sum.inl (0 : Fin 4), Sum.inl (0 : Fin 4), ?_⟩
  simp only [ILayer.comp, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Sum.inl ())]
  · rw [tentL2_col_zero_single, iMaxMinLayer1_entry_zero]
    simp [invSqrtTwo_ne_zero]
  · intro out _ hne
    rw [tentL2_col_zero_single]
    have hout : out ≠ Sum.inl () := hne
    simp [hout]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma vecResetFusedLayer_hasNonzero {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) :
    (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β)).HasNonzeroEntry := by
  refine ⟨Sum.inl (0 : Fin 4), Sum.inl (), ?_⟩
  simp only [ILayer.comp, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Sum.inl ())]
  · rw [vecResetL2_col_H_single, iMaxMinLayer1_entry_zero]
    simp [invSqrtTwo_ne_zero]
  · intro out _ hne
    rw [vecResetL2_col_H_single]
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma maskedFusedLayer_hasNonzero {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (c h : ℝ) (M : ι → ℝ) :
    (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M)).HasNonzeroEntry := by
  refine ⟨Sum.inl (0 : Fin 4), Sum.inl (0 : Fin 4), ?_⟩
  simp only [ILayer.comp, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Sum.inl ())]
  · rw [maskedL2_col_zero_single, iMaxMinLayer1_entry_zero]
    simp [invSqrtTwo_ne_zero]
  · intro out _ hne
    rw [maskedL2_col_zero_single]
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma tentBlock_allLayersNonzero {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) : (tentBlock (α := α) c t h).AllLayersNonzero := by
  simp only [tentBlock, IActBlock.AllLayersNonzero, IActNet.AllLayersNonzero]
  refine ⟨tentL1_hasNonzero c t α, tentFusedLayer_hasNonzero c h α, trivial⟩

lemma tentBlock_firstFullColumn {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) : (tentBlock (α := α) c t h).FirstFullColumn := by
  simp only [tentBlock, IActBlock.FirstFullColumn, IActNet.FirstFullColumn]
  exact tentL1_fullColumn c t α

lemma vecResetBlock_allLayersNonzero {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) : (vecResetBlock (ι := ι) (α := α) R β).AllLayersNonzero := by
  simp only [vecResetBlock, IActBlock.AllLayersNonzero, IActNet.AllLayersNonzero]
  refine ⟨vecResetL1_hasNonzero R β, vecResetFusedLayer_hasNonzero R β, trivial⟩

lemma vecResetBlock_firstFullColumn {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) : (vecResetBlock (ι := ι) (α := α) R β).FirstFullColumn := by
  simp only [vecResetBlock, IActBlock.FirstFullColumn, IActNet.FirstFullColumn]
  exact vecResetL1_fullColumn R β

lemma maskedBlock_allLayersNonzero {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (c t h : ℝ) (M β : ι → ℝ) :
    (maskedBlock (ι := ι) (α := α) c t h M β).AllLayersNonzero := by
  simp only [maskedBlock, IActBlock.AllLayersNonzero, IActNet.AllLayersNonzero]
  refine ⟨maskedL1_hasNonzero c t M β, maskedFusedLayer_hasNonzero c h M, trivial⟩

lemma maskedBlock_firstFullColumn {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (c t h : ℝ) (M β : ι → ℝ) :
    (maskedBlock (ι := ι) (α := α) c t h M β).FirstFullColumn := by
  simp only [maskedBlock, IActBlock.FirstFullColumn, IActNet.FirstFullColumn]
  exact maskedL1_fullColumn c t M β

lemma tentBlock_outputColumnSingleton {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) : (tentBlock (α := α) c t h).OutputColumnSingleton := by
  rcases iMaxMinLayer2_outputColumnSingleton (1 : ℝ) (Unit ⊕ α) with ⟨u, h, c0, hc, hcol⟩
  exact ⟨u, h, c0, hc, hcol⟩

lemma vecResetBlock_outputColumnSingleton {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) : (vecResetBlock (ι := ι) (α := α) R β).OutputColumnSingleton := by
  rcases iMaxMinLayer2_outputColumnSingleton (-1 : ℝ) (ι ⊕ α) with ⟨u, h, c0, hc, hcol⟩
  exact ⟨u, h, c0, hc, hcol⟩

lemma maskedBlock_outputColumnSingleton {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (c t h : ℝ) (M β : ι → ℝ) :
    (maskedBlock (ι := ι) (α := α) c t h M β).OutputColumnSingleton := by
  rcases iMaxMinLayer2_outputColumnSingleton (1 : ℝ) (Unit ⊕ (ι ⊕ α)) with ⟨u, h, c0, hc, hcol⟩
  exact ⟨u, h, c0, hc, hcol⟩

namespace Scan

/-! ## Embedding, chaining, and first-layer invariants -/

lemma embedBlock_allLayersNonzero {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] [Nonempty S]
    (e : S ≃ A) (B : IActBlock A μ A) (hB : B.AllLayersNonzero) :
    (embedBlock e B).AllLayersNonzero := by
  classical
  rcases B with ⟨hidden, out⟩
  simp only [IActBlock.AllLayersNonzero, IActNet.AllLayersNonzero] at hB ⊢
  simp only [embedBlock]
  cases hidden with
  | id A iA =>
      simp only [prefixLayer, IActNet.AllLayersNonzero]
      exact ⟨ILayer.perm_hasNonzero e, trivial⟩
  | relu iA iμ iA' L rest =>
      simp only [prefixLayer, IActNet.AllLayersNonzero]
      refine ⟨?_, ?_⟩
      · exact ILayer.comp_perm_hasNonzero L e hB.1
      · exact hB.2

lemma embedBlock_firstFullColumn {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) (hB : B.FirstFullColumn) :
    (embedBlock e B).FirstFullColumn := by
  classical
  rcases B with ⟨hidden, out⟩
  simp only [IActBlock.FirstFullColumn, IActNet.FirstFullColumn] at hB ⊢
  simp only [embedBlock]
  cases hidden with
  | id A iA =>
      exact ILayer.perm_fullColumn e
  | relu iA iμ iA' L rest =>
      simp only [prefixLayer, IActNet.FirstFullColumn]
      exact ILayer.comp_perm_fullColumn L e hB

lemma embedBlock_outputColumnSingleton {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) (hB : B.OutputColumnSingleton) :
    (embedBlock e B).OutputColumnSingleton := by
  classical
  rcases hB with ⟨u, h, c, hc, hcol⟩
  refine ⟨e.symm u, h, c, hc, ?_⟩
  intro s
  simp only [embedBlock, ILayer.comp, Matrix.mul_apply]
  have hsum : (∑ a : A, (ILayer.perm e.symm).W s a * B.out.W a h) =
      B.out.W (e s) h := by
    simp only [ILayer.perm, Matrix.of_apply]
    rw [Finset.sum_eq_single (e s)]
    · have heq : s = e.symm (e s) := (e.symm_apply_apply s).symm
      rw [if_pos heq, one_mul]
    · intro a _ hne
      have hsne : s ≠ e.symm a := by
        intro hs
        apply hne
        rw [hs, e.apply_symm_apply]
      rw [if_neg hsne, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum, hcol]
  by_cases hs : s = e.symm u
  · subst hs
    simp [e.apply_symm_apply]
  · have hes : e s ≠ u := by
      intro hes
      apply hs
      rw [← hes, e.symm_apply_apply]
    rw [if_neg hes, if_neg hs]

lemma IActBlock.chainBlock_allLayersNonzero {α μ ν : Type}
    [iα : Fintype α] [iμ : Fintype μ] [iν : Fintype ν] [DecidableEq α]
    (A : IActBlock α μ α) (B : IActBlock α ν α)
    (hA : A.AllLayersNonzero) (hB : B.AllLayersNonzero)
    (hAout : A.OutputColumnSingleton) (hBfull : B.FirstFullColumn) :
    (chainBlock A B).AllLayersNonzero := by
  classical
  letI : Fintype α := iα
  letI : Fintype μ := iμ
  letI : Fintype ν := iν
  rcases A with ⟨Ah, Ao⟩
  rcases B with ⟨Bh, Bo⟩
  simp only [IActBlock.AllLayersNonzero] at hA hB
  simp only [IActBlock.FirstFullColumn] at hBfull
  change (IActNet.comp Ah
    (prefixLayer inferInstance inferInstance inferInstance Ao Bh)).AllLayersNonzero
  refine IActNet.comp_allLayersNonzero Ah _ hA ?_
  have hprefix : (prefixLayer inferInstance inferInstance inferInstance Ao Bh).AllLayersNonzero := by
    cases Bh with
    | id α iα =>
        simp only [prefixLayer, IActNet.AllLayersNonzero]
        obtain ⟨u, h, c, hc, hcol⟩ := hAout
        refine ⟨⟨u, h, ?_⟩, trivial⟩
        have hval : Ao.W u h = c := by simpa using hcol u
        rw [hval]
        exact hc
    | relu iα' iμ' iν' L rest =>
        simp only [prefixLayer, IActNet.AllLayersNonzero]
        refine ⟨?_, ?_⟩
        · obtain ⟨u, h, c, hc, hcol⟩ := hAout
          obtain ⟨w, hw⟩ := hBfull u
          refine ⟨w, h, ?_⟩
          simp only [ILayer.comp, Matrix.mul_apply]
          rw [Finset.sum_eq_single u]
          · rw [hcol u]
            simp [hw, hc]
          · intro v _ hvu
            rw [hcol v]
            simp [hvu]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        · exact hB.2
  exact hprefix

lemma IActBlock.chainBlock_outputColumnSingleton {α μ ν : Type}
    [iα : Fintype α] [iμ : Fintype μ] [iν : Fintype ν] [DecidableEq α]
    (A : IActBlock α μ α) (B : IActBlock α ν α)
    (hBout : B.OutputColumnSingleton) :
    (chainBlock A B).OutputColumnSingleton :=
  hBout

lemma IActBlock.out_hasNonzero_of_outputColumnSingleton {α μ : Type}
    [iα : Fintype α] [iμ : Fintype μ] [DecidableEq α]
    (B : IActBlock α μ α) (h : B.OutputColumnSingleton) :
    B.out.HasNonzeroEntry := by
  obtain ⟨u, h0, c, hc, hcol⟩ := h
  refine ⟨u, h0, ?_⟩
  have hu : B.out.W u h0 = c := by simpa using hcol u
  rw [hu]
  exact hc

lemma IActBlock.chainBlock_firstFullColumn_of_pos {α μ ν : Type}
    [iα : Fintype α] [iμ : Fintype μ] [iν : Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α)
    (hApos : 0 < A.hidden.depth) (hA : A.FirstFullColumn) :
    (chainBlock A B).FirstFullColumn := by
  classical
  letI : Fintype α := iα
  letI : Fintype μ := iμ
  letI : Fintype ν := iν
  rcases A with ⟨Ah, Ao⟩
  rcases B with ⟨Bh, Bo⟩
  simp only [IActBlock.FirstFullColumn, chainBlock, IActNet.FirstFullColumn] at hA ⊢
  cases Ah with
  | id α iα => simp [IActNet.depth] at hApos
  | relu iα' iμ' iν' L rest => exact hA

noncomputable def SigBlock.AllLayersNonzero {S : Type} [Fintype S]
    (B : SigBlock S) : Prop :=
  letI : Fintype B.μ := B.iμ
  B.block.AllLayersNonzero

noncomputable def SigBlock.FirstFullColumn {S : Type} [Fintype S]
    (B : SigBlock S) : Prop :=
  letI : Fintype B.μ := B.iμ
  B.block.FirstFullColumn

noncomputable def SigBlock.OutputColumnSingleton {S : Type} [Fintype S] [DecidableEq S]
    (B : SigBlock S) : Prop :=
  letI : Fintype B.μ := B.iμ
  B.block.OutputColumnSingleton

lemma idSig_allLayersNonzero (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).AllLayersNonzero := by
  classical
  simp [SigBlock.AllLayersNonzero, idSig, IActBlock.AllLayersNonzero,
    IActNet.AllLayersNonzero, identityActBlock]

lemma idSig_outputColumnSingleton (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] :
    (idSig S).OutputColumnSingleton := by
  classical
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  refine ⟨s, s, 1, one_ne_zero, ?_⟩
  intro v
  simp [SigBlock.OutputColumnSingleton, idSig, identityActBlock, ILayer.id]
  rw [Matrix.one_apply]

lemma idSig_firstFullColumn (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).FirstFullColumn := by
  classical
  simp [SigBlock.FirstFullColumn, idSig, identityActBlock, IActBlock.FirstFullColumn,
    IActNet.FirstFullColumn]

lemma SigBlock.embed_allLayersNonzero {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S]
    (e : S ≃ A) (B : SigBlock A) (hB : B.AllLayersNonzero) :
    (SigBlock.embed e B).AllLayersNonzero := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  simpa [SigBlock.AllLayersNonzero, SigBlock.embed] using
    embedBlock_allLayersNonzero e BA hB

lemma SigBlock.embed_firstFullColumn {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : SigBlock A) (hB : B.FirstFullColumn) :
    (SigBlock.embed e B).FirstFullColumn := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  simpa [SigBlock.FirstFullColumn, SigBlock.embed] using
    embedBlock_firstFullColumn e BA hB

lemma SigBlock.embed_outputColumnSingleton {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : SigBlock A) (hB : B.OutputColumnSingleton) :
    (SigBlock.embed e B).OutputColumnSingleton := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  simpa [SigBlock.OutputColumnSingleton, SigBlock.embed] using
    embedBlock_outputColumnSingleton e BA hB

lemma SigBlock.chain_allLayersNonzero {S : Type} [Fintype S] [DecidableEq S]
    (A B : SigBlock S) (hA : A.AllLayersNonzero) (hB : B.AllLayersNonzero)
    (hAout : A.OutputColumnSingleton) (hBfull : B.FirstFullColumn) :
    (A.chain B).AllLayersNonzero := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  simpa [SigBlock.AllLayersNonzero, SigBlock.chain] using
    IActBlock.chainBlock_allLayersNonzero BA BB hA hB hAout hBfull

lemma SigBlock.chain_outputColumnSingleton {S : Type} [Fintype S] [DecidableEq S]
    (A B : SigBlock S) (hBout : B.OutputColumnSingleton) :
    (A.chain B).OutputColumnSingleton := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  simpa [SigBlock.OutputColumnSingleton, SigBlock.chain] using
    IActBlock.chainBlock_outputColumnSingleton BA BB hBout

lemma SigBlock.chain_firstFullColumn_of_left_pos {S : Type} [Fintype S] [DecidableEq S]
    (A B : SigBlock S) (hApos : 0 < A.depth) (hA : A.FirstFullColumn) :
    (A.chain B).FirstFullColumn := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  simpa [SigBlock.FirstFullColumn, SigBlock.depth, SigBlock.chain] using
    IActBlock.chainBlock_firstFullColumn_of_pos BA BB (by simpa [SigBlock.depth] using hApos) hA

lemma SigBlock.out_hasNonzero_of_outputColumnSingleton {S : Type} [Fintype S] [DecidableEq S]
    (B : SigBlock S) (h : B.OutputColumnSingleton) :
    letI : Fintype B.μ := B.iμ
    B.block.out.HasNonzeroEntry := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  have h' : BA.OutputColumnSingleton := by
    simpa [SigBlock.OutputColumnSingleton] using h
  exact IActBlock.out_hasNonzero_of_outputColumnSingleton BA h'

lemma chainList_props {S : Type} [Fintype S] [DecidableEq S]
    (A : SigBlock S) (hA : A.AllLayersNonzero) (hAout : A.OutputColumnSingleton) :
    ∀ (Bs : List (SigBlock S)),
      (∀ C ∈ Bs, C.AllLayersNonzero ∧ C.FirstFullColumn ∧ C.OutputColumnSingleton) →
      (chainList A Bs).AllLayersNonzero ∧
        (chainList A Bs).OutputColumnSingleton := by
  intro Bs
  induction Bs generalizing A with
  | nil => exact fun _ => ⟨hA, hAout⟩
  | cons C Cs ih =>
      intro hCs
      have hC : C.AllLayersNonzero ∧ C.FirstFullColumn ∧ C.OutputColumnSingleton :=
        hCs C (by simp)
      have hrest : ∀ D ∈ Cs, D.AllLayersNonzero ∧ D.FirstFullColumn ∧ D.OutputColumnSingleton := by
        intro D hD
        exact hCs D (by simp [hD])
      have hAC_all : (A.chain C).AllLayersNonzero :=
        SigBlock.chain_allLayersNonzero A C hA hC.1 hAout hC.2.1
      have hAC_out : (A.chain C).OutputColumnSingleton :=
        SigBlock.chain_outputColumnSingleton A C hC.2.2
      simpa [chainList] using ih (A.chain C) hAC_all hAC_out hrest

instance crossIdxNonempty (m : ℕ) : Nonempty (CrossIdx m) :=
  ⟨idxP (fun _ => false)⟩

lemma tentSig_allLayersNonzero {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : (tentSig s c hsc c0 t h).AllLayersNonzero := by
  classical
  let R := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let e : CrossIdx d ≃ MaxMid R := splitTwoEquiv s c hsc
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ R)
       iμ := inferInstance
       block := tentBlock (α := R) c0 t h } : SigBlock (MaxMid R))).AllLayersNonzero
  exact SigBlock.embed_allLayersNonzero e _ (tentBlock_allLayersNonzero c0 t h)

lemma tentSig_firstFullColumn {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : (tentSig s c hsc c0 t h).FirstFullColumn := by
  classical
  let R := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let e : CrossIdx d ≃ MaxMid R := splitTwoEquiv s c hsc
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ R)
       iμ := inferInstance
       block := tentBlock (α := R) c0 t h } : SigBlock (MaxMid R))).FirstFullColumn
  exact SigBlock.embed_firstFullColumn e _ (tentBlock_firstFullColumn c0 t h)

lemma tentSig_outputColumnSingleton {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : (tentSig s c hsc c0 t h).OutputColumnSingleton := by
  classical
  let R := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let e : CrossIdx d ≃ MaxMid R := splitTwoEquiv s c hsc
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ R)
       iμ := inferInstance
       block := tentBlock (α := R) c0 t h } : SigBlock (MaxMid R))).OutputColumnSingleton
  exact SigBlock.embed_outputColumnSingleton e _ (tentBlock_outputColumnSingleton c0 t h)

lemma vecResetSig_allLayersNonzero {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).AllLayersNonzero := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ VecState ι Rest := splitVecEquiv s coords hinj hnot
  change (SigBlock.embed e
    ({ μ := MaxHidden (ι ⊕ Rest)
       iμ := inferInstance
       block := vecResetBlock (ι := ι) (α := Rest) R β } : SigBlock (VecState ι Rest))).AllLayersNonzero
  exact SigBlock.embed_allLayersNonzero e _ (vecResetBlock_allLayersNonzero R β)

lemma vecResetSig_firstFullColumn {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).FirstFullColumn := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ VecState ι Rest := splitVecEquiv s coords hinj hnot
  change (SigBlock.embed e
    ({ μ := MaxHidden (ι ⊕ Rest)
       iμ := inferInstance
       block := vecResetBlock (ι := ι) (α := Rest) R β } : SigBlock (VecState ι Rest))).FirstFullColumn
  exact SigBlock.embed_firstFullColumn e _ (vecResetBlock_firstFullColumn R β)

lemma vecResetSig_outputColumnSingleton {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).OutputColumnSingleton := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ VecState ι Rest := splitVecEquiv s coords hinj hnot
  change (SigBlock.embed e
    ({ μ := MaxHidden (ι ⊕ Rest)
       iμ := inferInstance
       block := vecResetBlock (ι := ι) (α := Rest) R β } : SigBlock (VecState ι Rest))).OutputColumnSingleton
  exact SigBlock.embed_outputColumnSingleton e _ (vecResetBlock_outputColumnSingleton R β)

lemma maskedSig_allLayersNonzero {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).AllLayersNonzero := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ MaxMid (ι ⊕ Rest) :=
    splitMaskEquiv s c hsc coords hinj hnotS hnotC
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
       iμ := inferInstance
       block := maskedBlock (ι := ι) (α := Rest) c0 t h M β } :
        SigBlock (MaxMid (ι ⊕ Rest)))).AllLayersNonzero
  exact SigBlock.embed_allLayersNonzero e _ (maskedBlock_allLayersNonzero c0 t h M β)

lemma maskedSig_firstFullColumn {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).FirstFullColumn := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ MaxMid (ι ⊕ Rest) :=
    splitMaskEquiv s c hsc coords hinj hnotS hnotC
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
       iμ := inferInstance
       block := maskedBlock (ι := ι) (α := Rest) c0 t h M β } :
        SigBlock (MaxMid (ι ⊕ Rest)))).FirstFullColumn
  exact SigBlock.embed_firstFullColumn e _ (maskedBlock_firstFullColumn c0 t h M β)

lemma maskedSig_outputColumnSingleton {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).OutputColumnSingleton := by
  classical
  let Rest := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let e : CrossIdx m ≃ MaxMid (ι ⊕ Rest) :=
    splitMaskEquiv s c hsc coords hinj hnotS hnotC
  change (SigBlock.embed e
    ({ μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
       iμ := inferInstance
       block := maskedBlock (ι := ι) (α := Rest) c0 t h M β } :
        SigBlock (MaxMid (ι ⊕ Rest)))).OutputColumnSingleton
  exact SigBlock.embed_outputColumnSingleton e _ (maskedBlock_outputColumnSingleton c0 t h M β)

lemma tentSig_depth_pos {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : 0 < (tentSig s c hsc c0 t h).depth := by
  classical
  simp [SigBlock.depth, tentSig, embedBlock, prefixLayer, tentBlock, IActNet.depth]

lemma vecResetSig_depth_pos {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    0 < (vecResetSig s coords hinj hnot R β).depth := by
  classical
  simp [SigBlock.depth, vecResetSig, embedBlock, prefixLayer, vecResetBlock, IActNet.depth]

lemma geomStep_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : (geomStep lev q a).AllLayersNonzero := by
  unfold geomStep
  exact tentSig_allLayersNonzero _ _ _ _ _ _

lemma geomStep_firstFullColumn {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : (geomStep lev q a).FirstFullColumn := by
  unfold geomStep
  exact tentSig_firstFullColumn _ _ _ _ _ _

lemma geomStep_outputColumnSingleton {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : (geomStep lev q a).OutputColumnSingleton := by
  unfold geomStep
  exact tentSig_outputColumnSingleton _ _ _ _ _ _

lemma geomStep_depth_pos {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : 0 < (geomStep lev q a).depth := by
  unfold geomStep
  exact tentSig_depth_pos _ _ _ _ _ _

lemma resetP_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetP lev A η a).AllLayersNonzero := by
  unfold resetP
  exact vecResetSig_allLayersNonzero _ _ _ _ _ _

lemma resetP_firstFullColumn {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetP lev A η a).FirstFullColumn := by
  unfold resetP
  exact vecResetSig_firstFullColumn _ _ _ _ _ _

lemma resetP_outputColumnSingleton {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetP lev A η a).OutputColumnSingleton := by
  unfold resetP
  exact vecResetSig_outputColumnSingleton _ _ _ _ _ _

lemma resetP_depth_pos {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : 0 < (resetP lev A η a).depth := by
  unfold resetP
  exact vecResetSig_depth_pos _ _ _ _ _ _

lemma resetN_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetN lev A η a).AllLayersNonzero := by
  unfold resetN
  exact vecResetSig_allLayersNonzero _ _ _ _ _ _

lemma resetN_firstFullColumn {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetN lev A η a).FirstFullColumn := by
  unfold resetN
  exact vecResetSig_firstFullColumn _ _ _ _ _ _

lemma resetN_outputColumnSingleton {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetN lev A η a).OutputColumnSingleton := by
  unfold resetN
  exact vecResetSig_outputColumnSingleton _ _ _ _ _ _

lemma resetBlock_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : (resetBlock lev A a).AllLayersNonzero := by
  unfold resetBlock
  exact SigBlock.chain_allLayersNonzero _ _
    (resetP_allLayersNonzero lev A _ a) (resetN_allLayersNonzero lev A _ a)
    (resetP_outputColumnSingleton lev A _ a) (resetN_firstFullColumn lev A _ a)

lemma resetBlock_firstFullColumn {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : (resetBlock lev A a).FirstFullColumn := by
  unfold resetBlock
  exact SigBlock.chain_firstFullColumn_of_left_pos _ _
    (resetP_depth_pos lev A _ a) (resetP_firstFullColumn lev A _ a)

lemma resetBlock_outputColumnSingleton {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : (resetBlock lev A a).OutputColumnSingleton := by
  unfold resetBlock
  exact SigBlock.chain_outputColumnSingleton _ _ (resetN_outputColumnSingleton lev A _ a)

lemma insertBlock_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (insertBlock lev e a a0).AllLayersNonzero := by
  classical
  unfold insertBlock
  exact maskedSig_allLayersNonzero _ _ _ _ _ _ _ _ _ _ _ _

lemma insertBlock_firstFullColumn {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (insertBlock lev e a a0).FirstFullColumn := by
  classical
  unfold insertBlock
  exact maskedSig_firstFullColumn _ _ _ _ _ _ _ _ _ _ _ _

lemma insertBlock_outputColumnSingleton {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (insertBlock lev e a a0).OutputColumnSingleton := by
  classical
  unfold insertBlock
  exact maskedSig_outputColumnSingleton _ _ _ _ _ _ _ _ _ _ _ _

lemma idSig_chain_firstFullColumn {S : Type} [Fintype S] [DecidableEq S]
    (B : SigBlock S) (hB : B.FirstFullColumn) :
    ((idSig S).chain B).FirstFullColumn := by
  classical
  rcases B with ⟨μ, iμ, BB⟩
  letI : Fintype μ := iμ
  rcases BB with ⟨hidden, out⟩
  simp only [SigBlock.FirstFullColumn, SigBlock.chain, chainBlock, IActBlock.FirstFullColumn,
    idSig, identityActBlock, IActNet.comp, prefixLayer] at hB ⊢
  cases hidden with
  | id α iα =>
      intro j
      refine ⟨j, ?_⟩
      simp [ILayer.id]
  | relu iα iμ' iβ L rest =>
      simp only [IActNet.FirstFullColumn] at hB ⊢
      intro j
      obtain ⟨i, hi⟩ := hB j
      refine ⟨i, ?_⟩
      simpa [ILayer.comp, ILayer.id] using hi

lemma geomRun_succ_depth_pos {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (N : ℕ) (hN : N + 1 ≤ 2 ^ lev q.succ) :
    0 < (geomRun lev q (N + 1) hN).depth := by
  unfold geomRun
  have hB := geomStep_depth_pos lev q ⟨N, Nat.lt_of_succ_le hN⟩
  rw [SigBlock.depth_chain _ _ hB]
  omega

lemma geomRun_props {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    ∀ (N : ℕ) (hN : N ≤ 2 ^ lev q.succ),
      (geomRun lev q N hN).AllLayersNonzero ∧
        (geomRun lev q N hN).FirstFullColumn ∧
        (geomRun lev q N hN).OutputColumnSingleton
  | 0, _ => by
      simp [geomRun, idSig_allLayersNonzero, idSig_firstFullColumn,
        idSig_outputColumnSingleton]
  | N + 1, hN => by
      let A := geomRun lev q N (Nat.le_of_succ_le hN)
      let B := geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩
      have hA := geomRun_props lev q N (Nat.le_of_succ_le hN)
      have hB : B.AllLayersNonzero ∧ B.FirstFullColumn ∧ B.OutputColumnSingleton := by
        simpa [B] using ⟨geomStep_allLayersNonzero lev q ⟨N, Nat.lt_of_succ_le hN⟩,
          geomStep_firstFullColumn lev q ⟨N, Nat.lt_of_succ_le hN⟩,
          geomStep_outputColumnSingleton lev q ⟨N, Nat.lt_of_succ_le hN⟩⟩
      have hAll : (A.chain B).AllLayersNonzero :=
        SigBlock.chain_allLayersNonzero A B hA.1 hB.1 hA.2.2 hB.2.1
      have hFull : (A.chain B).FirstFullColumn := by
        cases N with
        | zero =>
            simpa [A, B, geomRun] using idSig_chain_firstFullColumn B hB.2.1
        | succ N' =>
            have hApos : 0 < A.depth := by
              simpa [A] using geomRun_succ_depth_pos lev q N' (Nat.le_of_succ_le hN)
            exact SigBlock.chain_firstFullColumn_of_left_pos A B hApos hA.2.1
      have hOut : (A.chain B).OutputColumnSingleton :=
        SigBlock.chain_outputColumnSingleton A B hB.2.2
      simpa [geomRun, A, B] using ⟨hAll, hFull, hOut⟩

lemma geomBlock_props {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (geomBlock lev q).AllLayersNonzero ∧
      (geomBlock lev q).FirstFullColumn ∧
      (geomBlock lev q).OutputColumnSingleton := by
  simpa [geomBlock] using geomRun_props lev q (2 ^ lev q.succ) (le_refl _)

lemma geomSteps_props {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    ∀ C ∈ geomSteps lev,
      C.AllLayersNonzero ∧ C.FirstFullColumn ∧ C.OutputColumnSingleton := by
  intro C hC
  rcases (show ∃ q : Fin m, geomBlock lev q = C by simpa [geomSteps] using hC) with ⟨q, rfl⟩
  exact geomBlock_props lev q

lemma outerStep_props {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev) :
    ∀ C ∈ outerStep lev e A a,
      C.AllLayersNonzero ∧ C.FirstFullColumn ∧ C.OutputColumnSingleton := by
  intro C hC
  have hC' : C = resetBlock lev A a ∨ ∃ a0 : InnerCell lev, insertBlock lev e a a0 = C := by
    simpa [outerStep] using hC
  rcases hC' with rfl | ⟨a0, rfl⟩
  · exact ⟨resetBlock_allLayersNonzero lev A a,
      resetBlock_firstFullColumn lev A a, resetBlock_outputColumnSingleton lev A a⟩
  · exact ⟨insertBlock_allLayersNonzero lev e a a0,
      insertBlock_firstFullColumn lev e a a0, insertBlock_outputColumnSingleton lev e a a0⟩

lemma coeffSteps_props {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    ∀ C ∈ coeffSteps lev e A,
      C.AllLayersNonzero ∧ C.FirstFullColumn ∧ C.OutputColumnSingleton := by
  intro C hC
  simp only [coeffSteps, List.mem_flatMap] at hC
  obtain ⟨a, _, hCa⟩ := hC
  exact outerStep_props lev e A a C hCa

lemma fullScan_props {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (fullScan lev e A).AllLayersNonzero ∧ (fullScan lev e A).OutputColumnSingleton := by
  classical
  unfold fullScan
  apply chainList_props
  · exact idSig_allLayersNonzero (CrossIdx m)
  · exact idSig_outputColumnSingleton (CrossIdx m)
  · intro C hC
    rcases List.mem_append.mp hC with hg | hc
    · exact geomSteps_props lev C hg
    · exact coeffSteps_props lev e A C hc

lemma ILayer.sumMap_hasNonzero {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [Fintype β] (L : ILayer α β) (h : L.HasNonzeroEntry) :
    (ILayer.sumMap (P := P) L).HasNonzeroEntry := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨Sum.inr i, Sum.inr j, ?_⟩
  simpa [ILayer.sumMap] using hij

lemma ILayer.blockDiag_hasNonzero_of_right {α₁ β₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (L₁ : ILayer α₁ β₁) (L₂ : ILayer α₂ β₂) (h : L₂.HasNonzeroEntry) :
    (ILayer.blockDiag L₁ L₂).HasNonzeroEntry := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨Sum.inr i, Sum.inr j, ?_⟩
  simpa [ILayer.blockDiag] using hij

lemma IActNet.sumMap_allLayersNonzero {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ)
    (h : net.AllLayersNonzero) :
    (IActNet.sumMap (P := P) net).AllLayersNonzero := by
  induction net with
  | id α iα => trivial
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype μ := iμ
      simp only [IActNet.sumMap, IActNet.AllLayersNonzero] at h ⊢
      exact ⟨ILayer.sumMap_hasNonzero L h.1, ih h.2⟩

lemma IActNet.append_allLayersNonzero {α β γ : Type}
    {iα : Fintype α} {iβ : Fintype β} {iγ : Fintype γ}
    (net : IActNet α iα β iβ) :
    ∀ (L : ILayer β γ), net.AllLayersNonzero → L.HasNonzeroEntry →
      (IActNet.append net iγ L).AllLayersNonzero := by
  induction net with
  | id α iα => intro L hnet hL; exact ⟨hL, trivial⟩
  | @relu α β μ iα iμ iβ L₁ rest ih =>
      intro L hnet hL
      letI : Fintype μ := iμ
      simp only [IActNet.append, IActNet.AllLayersNonzero] at hnet ⊢
      exact ⟨hnet.1, ih L hnet.2 hL⟩

lemma crossInitLayer_hasNonzero (m : ℕ) : (crossInitLayer m).HasNonzeroEntry := by
  refine ⟨idxX (m := m) 0, 0, ?_⟩
  simp [crossInitLayer, idxX]

lemma liftedScanIAct_allLayersNonzero {m q : ℕ} (B : SigBlock (CrossIdx m))
    (hB : B.AllLayersNonzero) (hBout : B.OutputColumnSingleton) :
    (liftedScanIAct (m := m) (q := q) B).AllLayersNonzero := by
  classical
  letI : Fintype B.μ := B.iμ
  let initNet : IActNet (Fin q ⊕ Fin (m + 1)) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.relu inferInstance inferInstance inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m))
      (IActNet.id (Fin q ⊕ CrossIdx m) inferInstance)
  let blockNet : IActNet (Fin q ⊕ CrossIdx m) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.append (IActNet.sumMap (P := Fin q) B.block.hidden) inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)
  have hB' : B.block.hidden.AllLayersNonzero := by
    simpa [SigBlock.AllLayersNonzero] using hB
  have hBout' : B.block.OutputColumnSingleton := by
    simpa [SigBlock.OutputColumnSingleton] using hBout
  have hinit : initNet.AllLayersNonzero := by
    simp only [initNet, IActNet.AllLayersNonzero, IActNet.evalVec]
    exact ⟨ILayer.blockDiag_hasNonzero_of_right _ _ (crossInitLayer_hasNonzero m), trivial⟩
  have hsum : (IActNet.sumMap (P := Fin q) B.block.hidden).AllLayersNonzero :=
    IActNet.sumMap_allLayersNonzero _ hB'
  have hout : (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out).HasNonzeroEntry :=
    ILayer.blockDiag_hasNonzero_of_right _ _
      (by simpa [ILayer.HasNonzeroEntry] using
        IActBlock.out_hasNonzero_of_outputColumnSingleton B.block hBout')
  have hblock : blockNet.AllLayersNonzero := by
    simpa [blockNet, IActNet.AllLayersNonzero] using
      IActNet.append_allLayersNonzero _ _ hsum hout
  unfold liftedScanIAct
  exact IActNet.comp_allLayersNonzero initNet blockNet hinit hblock

lemma liftedFullScan_allLayersNonzero {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).AllLayersNonzero := by
  have h := fullScan_props lev e A
  exact liftedScanIAct_allLayersNonzero _ h.1 h.2

lemma crossFactorScale_ne_zero {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (hA : A ≠ 0) (g : Branch m) (i : Fin (m + 1)) :
    crossFactorScale lev A g i ≠ 0 := by
  rcases g with η | η
  · induction i using Fin.cases with
    | zero => simp [crossFactorScale, hA]
    | succ r => simp [crossFactorScale, (geomB_pos lev r).ne']
  · induction i using Fin.cases with
    | zero => simp [crossFactorScale, hA]
    | succ r => simp [crossFactorScale, (geomB_pos lev r).ne']

lemma liftedFactorILayer_hasNonzero {d q m : ℕ} (hd : 0 < d)
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) (hA : A ≠ 0) :
    (liftedFactorILayer (m := m) coordEquiv lev A).HasNonzeroEntry := by
  classical
  let g0 : Branch m := Sum.inl (fun _ => false)
  let j0 : Fin d := ⟨0, hd⟩
  rcases hcoord : coordEquiv j0 with p | i
  · let eps : Parity q := fun _ => true
    let out : LiftedBranch m q × Fin d := ((g0, eps), j0)
    refine ⟨out, Sum.inl p, ?_⟩
    simp [liftedFactorILayer, out, g0, eps, hcoord]
  · let eps : Parity q := fun _ => false
    let out : LiftedBranch m q × Fin d := ((g0, eps), j0)
    refine ⟨out, Sum.inr (crossFactorTarget g0 i), ?_⟩
    simp [liftedFactorILayer, out, g0, eps, hcoord,
      crossFactorScale_ne_zero lev A hA g0 i]

lemma liftedNormLayer_hasNonzero {d q m : ℕ} (hd : 0 < d)
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (A : ℝ) (hA : A ≠ 0) :
    (liftedNormLayer (m := m) coordEquiv lev A).HasNonzeroEntry := by
  classical
  let eOut := Fintype.equivFin (Fin q ⊕ CrossIdx m)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let eFac : (LiftedBranch m q × Fin d) ≃
      Fin (Fintype.card (LiftedBranch m q) * d) :=
    (Equiv.prodCongr eb (Equiv.refl (Fin d))).trans finProdFinEquiv
  unfold liftedNormLayer
  exact ILayer.toFinLayer_hasNonzero eOut eFac _
    (liftedFactorILayer_hasNonzero hd coordEquiv lev A hA)

lemma Layer.id_hasNonzero {n : ℕ} (hn : 0 < n) : (Layer.id n).HasNonzeroEntry := by
  refine ⟨⟨0, hn⟩, ⟨0, hn⟩, ?_⟩
  simp [Layer.id]

lemma Layer.comp_id {m n : ℕ} (L : Layer m n) : L.comp (Layer.id n) = L := by
  cases L with
  | mk W b =>
      simp [Layer.comp, Layer.id, Matrix.mul_one]

lemma padLayer_hasNonzero {k P : ℕ} (h : k ≤ P) (hk : 0 < k) :
    (padLayer k P h).HasNonzeroEntry := by
  let i : Fin P := ⟨0, lt_of_lt_of_le hk h⟩
  let j : Fin k := ⟨0, hk⟩
  have heq : i = Fin.castLE h j := by ext; rfl
  refine ⟨i, j, ?_⟩
  simp [padLayer, heq]

lemma prodNet_hasNonzero (k B : ℕ) (hk : 2 ≤ k) :
    (prodNet k B hk).AllLayersNonzero := by
  unfold prodNet
  dsimp only
  exact ⟨padLayer_hasNonzero (Nat.le_pow_clog (by norm_num) k) (by omega),
    prodCore_hasNonzero B (Nat.clog 2 k)⟩

lemma ActNet.toNet_allLayersNonzero {n m : ℕ} (net : ActNet n m) (hm : 0 < m) :
    net.AllLayersNonzero → net.toNet.AllLayersNonzero := by
  induction net with
  | id n =>
      intro h
      simp [ActNet.toNet, Net.AllLayersNonzero]
      exact Layer.id_hasNonzero hm
  | relu L rest ih =>
      intro h
      simp only [ActNet.toNet, Net.AllLayersNonzero, ActNet.AllLayersNonzero] at h ⊢
      exact ⟨h.1, ih hm h.2⟩

lemma liftedProdNet_allLayersNonzero {d m q B : ℕ} (hd : 2 ≤ d) :
    (liftedProdNet (m := m) (q := q) d B hd).AllLayersNonzero := by
  classical
  let N := Fintype.card (LiftedBranch m q)
  let b0 : LiftedBranch m q :=
    ((Sum.inl (fun _ : Fin m => false) : Branch m), (fun _ : Fin q => false))
  have hNpos : 0 < N := by
    unfold N
    exact Fintype.card_pos_iff.mpr ⟨b0⟩
  have hprod : (prodNet d B hd).AllLayersNonzero := prodNet_hasNonzero d B hd
  have hpar : (ActNet.par N (prodNet d B hd)).AllLayersNonzero :=
    ActNet.allLayersNonzero_par (prodNet d B hd) hNpos hprod
  have houtpos : 0 < N * 1 := by omega
  dsimp [liftedProdNet]
  exact ActNet.toNet_allLayersNonzero _ houtpos hpar

end Scan

/-! ## Networks whose final affine layer is the identity -/

namespace Net

/-- A network ends with an identity affine layer.  This is an indexed predicate so the
input and output dimensions of that final layer are definitionally equal. -/
inductive EndsWithId : {n m : ℕ} → Net n m → Prop
  | affine (n : ℕ) : EndsWithId (.affine (Layer.id n))
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
      EndsWithId rest → EndsWithId (.relu L rest)

lemma appendLayer_endsWithId {n m p : ℕ} (net : Net n m) (A : Layer p m) :
    (Net.appendLayer net A).EndsWithId := by
  induction net with
  | affine L =>
      exact Net.EndsWithId.relu (A.comp L) (.affine (Layer.id p))
        (Net.EndsWithId.affine p)
  | relu L rest ih =>
      exact Net.EndsWithId.relu L (Net.appendLayer rest A) (ih A)

lemma appendLayer_allLayersNonzero_of_endsWithId {n m p : ℕ}
    (net : Net n m) (A : Layer p m) (hend : net.EndsWithId)
    (hn : net.AllLayersNonzero) (hA : A.HasNonzeroEntry) :
    (Net.appendLayer net A).AllLayersNonzero := by
  cases net with
  | affine L =>
      cases hend
      have hp : 0 < p := by
        rcases hA with ⟨i, _, _⟩
        have := i.isLt
        omega
      simp only [Net.appendLayer, Net.AllLayersNonzero]
      refine ⟨?_, Scan.Layer.id_hasNonzero hp⟩
      simpa [Scan.Layer.comp_id] using hA
  | relu L rest =>
      cases hend with
      | relu _ _ hrest =>
          simp only [Net.AllLayersNonzero] at hn ⊢
          exact ⟨hn.1, appendLayer_allLayersNonzero_of_endsWithId rest A hrest hn.2 hA⟩

lemma comp_allLayersNonzero_of_endsWithId :
    {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
      net₁.EndsWithId → net₁.AllLayersNonzero → net₂.AllLayersNonzero →
      (Net.comp net₁ net₂).AllLayersNonzero
  | _, _, _, .affine L, net₂, hend, _, hn₂ => by
      cases hend
      cases net₂ with
      | affine L₂ =>
          simp only [Net.AllLayersNonzero] at hn₂ ⊢
          simpa [Net.comp, Scan.Layer.comp_id] using hn₂
      | relu L₂ rest =>
          simp only [Net.AllLayersNonzero] at hn₂ ⊢
          refine ⟨?_, hn₂.2⟩
          simpa [Net.comp, Scan.Layer.comp_id] using hn₂.1
  | _, _, _, .relu L rest, net₂, hend, hn₁, hn₂ => by
      cases hend with
      | relu _ _ hrest =>
          simp only [Net.AllLayersNonzero] at hn₁ ⊢
          exact ⟨hn₁.1,
            comp_allLayersNonzero_of_endsWithId rest net₂ hrest hn₁.2 hn₂⟩

lemma comp_endsWithId :
    {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
      net₁.EndsWithId → net₂.EndsWithId → (Net.comp net₁ net₂).EndsWithId
  | _, _, _, .affine L, net₂, h₁, h₂ => by
      cases h₁
      cases net₂ with
      | affine L₂ =>
          cases h₂
          simp only [Net.comp]
          rw [Scan.Layer.comp_id]
          exact Net.EndsWithId.affine _
      | relu L₂ rest =>
          cases h₂ with
          | relu _ _ hrest =>
              exact Net.EndsWithId.relu (L₂.comp (Layer.id _)) rest hrest
  | _, _, _, .relu L rest, net₂, h₁, h₂ => by
      cases h₁ with
      | relu _ _ hrest =>
          exact Net.EndsWithId.relu L (Net.comp rest net₂)
            (comp_endsWithId rest net₂ hrest h₂)

end Net

namespace ActNet

lemma toNet_endsWithId {n m : ℕ} (net : ActNet n m) :
    (ActNet.toNet net).EndsWithId := by
  induction net with
  | id n => exact Net.EndsWithId.affine n
  | relu L rest ih => exact Net.EndsWithId.relu L (ActNet.toNet rest) ih

end ActNet

namespace ILayer

lemma toFinLayer_id {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) :
    (ILayer.id α).toFinLayer e e = Layer.id n := by
  refine congrArg₂ Layer.mk ?_ ?_
  · ext i j
    have hiff : e.symm i = e.symm j ↔ i = j := e.symm.injective.eq_iff
    simp [ILayer.toFinLayer, ILayer.id, Layer.id, Matrix.one_apply, hiff]
  · funext i
    simp [ILayer.toFinLayer, ILayer.id, Layer.id]

end ILayer

namespace IActNet

lemma toNet_endsWithId {α β : Type}
    {iα : Fintype α} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    (IActNet.toNet net).EndsWithId := by
  classical
  induction net with
  | id α iα =>
      letI : Fintype α := iα
      simp only [IActNet.toNet, IActNet.toNetWith]
      have h := ILayer.toFinLayer_id (α := α) (Fintype.equivFin α)
      have hcong : Net.EndsWithId
          (Net.affine ((ILayer.id α).toFinLayer
            (Fintype.equivFin α) (Fintype.equivFin α))) =
          Net.EndsWithId (Net.affine (Layer.id (Fintype.card α))) :=
        congrArg (fun X : Layer (Fintype.card α) (Fintype.card α) =>
          Net.EndsWithId (Net.affine X)) h
      exact Eq.mpr hcong (Net.EndsWithId.affine (Fintype.card α))
  | relu iα₁ iμ iβ₁ L rest ih =>
      simp only [IActNet.toNet, IActNet.toNetWith]
      exact Net.EndsWithId.relu _ _ ih

end IActNet

namespace Scan

lemma initILayer_hasNonzero {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) :
    (initILayer (m := m) coordEquiv).HasNonzeroEntry := by
  let i : Fin (m + 1) := 0
  refine ⟨Sum.inr i, coordEquiv.symm (Sum.inr i), ?_⟩
  simp [initILayer]

lemma liftedCoreNet_allLayersNonzero {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : A ≠ 0)
    (hd : 2 ≤ d) :
    (liftedCoreNet coordEquiv lev e A B hd).AllLayersNonzero := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  have hinit : initLayer.HasNonzeroEntry :=
    ILayer.toFinLayer_hasNonzero _ _ _ (initILayer_hasNonzero coordEquiv)
  have hscanIAct : (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet.AllLayersNonzero :=
    IActNet.toNet_allLayersNonzero _ (liftedFullScan_allLayersNonzero lev e A)
  have hscanAll : scanNet.AllLayersNonzero := ⟨hinit, hscanIAct⟩
  have hscanEnd : scanNet.EndsWithId := by
    dsimp [scanNet]
    exact Net.EndsWithId.relu initLayer
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
      (IActNet.toNet_endsWithId _)
  have hnormLayer : (liftedNormLayer (m := m) coordEquiv lev A).HasNonzeroEntry :=
    liftedNormLayer_hasNonzero (by omega) coordEquiv lev A hA
  have hnormAll : normNet.AllLayersNonzero := by
    dsimp [normNet]
    exact Net.appendLayer_allLayersNonzero_of_endsWithId scanNet _ hscanEnd hscanAll hnormLayer
  have hprodAll : prodAll.AllLayersNonzero :=
    liftedProdNet_allLayersNonzero (m := m) (q := q) (d := d) (B := B) hd
  have hnormEnd : normNet.EndsWithId :=
    Net.appendLayer_endsWithId scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  have hprodEnd : prodAll.EndsWithId := by
    dsimp [prodAll, liftedProdNet]
    exact ActNet.toNet_endsWithId _
  unfold liftedCoreNet
  change (Net.comp normNet prodAll).AllLayersNonzero
  exact Net.comp_allLayersNonzero_of_endsWithId normNet prodAll hnormEnd hnormAll hprodAll

lemma liftedCoreNet_endsWithId {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (hd : 2 ≤ d) :
    (liftedCoreNet coordEquiv lev e A B hd).EndsWithId := by
  classical
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  let initLayer : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let scanNet : Net d (Fintype.card (Fin q ⊕ CrossIdx m)) :=
    Net.relu initLayer (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet
  let normNet : Net d (Fintype.card (LiftedBranch m q) * d) :=
    Net.appendLayer scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  let prodAll := liftedProdNet (m := m) (q := q) d B hd
  have hnormEnd : normNet.EndsWithId :=
    Net.appendLayer_endsWithId scanNet (liftedNormLayer (m := m) coordEquiv lev A)
  have hprodEnd : prodAll.EndsWithId := by
    dsimp [prodAll, liftedProdNet]
    exact ActNet.toNet_endsWithId _
  unfold liftedCoreNet
  change (Net.comp normNet prodAll).EndsWithId
  exact Net.comp_endsWithId normNet prodAll hnormEnd hprodEnd

lemma liftedReadoutLayer_hasNonzero {m q : ℕ} {A : ℝ} (hA : A ≠ 0) :
    (liftedReadoutLayer (m := m) (q := q) A).HasNonzeroEntry := by
  classical
  let b0 : LiftedBranch m q :=
    (Sum.inl (fun _ : Fin m => false), (fun _ : Fin q => false))
  let eb := Fintype.equivFin (LiftedBranch m q)
  let col : Fin (Fintype.card (LiftedBranch m q) * 1) :=
    finProdFinEquiv (eb b0, (0 : Fin 1))
  refine ⟨(0 : Fin 1), col, ?_⟩
  have hpair : finProdFinEquiv.symm col = (eb b0, (0 : Fin 1)) := by
    dsimp [col]
    exact finProdFinEquiv.symm_apply_apply _
  have hcol : eb.symm (finProdFinEquiv.symm col).1 = b0 := by
    rw [hpair]
    simp
  simp only [liftedReadoutLayer, Matrix.of_apply]
  rw [hcol]
  simp [scanSign, b0, hA]

lemma liftedPinnedReadoutLayer_hasNonzero {m q : ℕ} {A : ℝ} (hA : A ≠ 0)
    (eps : Parity q) :
    (liftedPinnedReadoutLayer (m := m) (q := q) A eps).HasNonzeroEntry := by
  classical
  let b0 : LiftedBranch m q :=
    (Sum.inl (fun _ : Fin m => false), eps)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let col : Fin (Fintype.card (LiftedBranch m q) * 1) :=
    finProdFinEquiv (eb b0, (0 : Fin 1))
  refine ⟨(0 : Fin 1), col, ?_⟩
  have hpair : finProdFinEquiv.symm col = (eb b0, (0 : Fin 1)) := by
    dsimp [col]
    exact finProdFinEquiv.symm_apply_apply _
  have hcol : eb.symm (finProdFinEquiv.symm col).1 = b0 := by
    rw [hpair]
    simp
  simp only [liftedPinnedReadoutLayer, Matrix.of_apply]
  rw [hcol]
  simp [scanSign, b0, hA]

lemma liftedPinnedDetailNet_allLayersNonzero {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : A ≠ 0)
    (hd : 2 ≤ d) (eps : Parity q) :
    (liftedPinnedDetailNet coordEquiv lev e A B hd eps).AllLayersNonzero := by
  have hcore : (liftedCoreNet coordEquiv lev e A B hd).AllLayersNonzero :=
    liftedCoreNet_allLayersNonzero (B := B) coordEquiv lev e hA hd
  have hcoreEnd := liftedCoreNet_endsWithId (B := B) coordEquiv lev e A hd
  have hout : (liftedPinnedReadoutLayer (m := m) (q := q) A eps).HasNonzeroEntry :=
    liftedPinnedReadoutLayer_hasNonzero hA eps
  have h := Net.comp_allLayersNonzero_of_endsWithId
    (liftedCoreNet coordEquiv lev e A B hd)
    (Net.affine (liftedPinnedReadoutLayer (m := m) (q := q) A eps))
    hcoreEnd hcore hout
  simpa [liftedPinnedDetailNet] using h

lemma liftedDetailNet_eq_comp {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (hd : 2 ≤ d) :
    liftedDetailNet coordEquiv lev e A B hd =
      Net.comp (liftedCoreNet coordEquiv lev e A B hd)
        (Net.affine (liftedReadoutLayer (m := m) (q := q) A)) := by
  rfl

lemma liftedDetailNet_allLayersNonzero {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : A ≠ 0)
    (hd : 2 ≤ d) :
    (liftedDetailNet coordEquiv lev e A B hd).AllLayersNonzero := by
  rw [liftedDetailNet_eq_comp]
  have hcore := liftedCoreNet_allLayersNonzero (B := B) coordEquiv lev e hA hd
  have hcoreEnd := liftedCoreNet_endsWithId (B := B) coordEquiv lev e A hd
  have hout := liftedReadoutLayer_hasNonzero (m := m) (q := q) hA
  exact Net.comp_allLayersNonzero_of_endsWithId
    (liftedCoreNet coordEquiv lev e A B hd)
    (Net.affine (liftedReadoutLayer (m := m) (q := q) A))
    hcoreEnd hcore hout

lemma liftedPinnedDetailNet_ssnpp_pos {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : A ≠ 0)
    (hd : 2 ≤ d) (eps : Parity q) :
    0 < Net.ssnpp (liftedPinnedDetailNet coordEquiv lev e A B hd eps) :=
  Net.ssnpp_pos_of_allLayersNonzero _ (by omega)
    (liftedPinnedDetailNet_allLayersNonzero coordEquiv lev e hA hd eps)

lemma liftedDetailNet_ssnpp_pos {d q m B : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : A ≠ 0)
    (hd : 2 ≤ d) :
    0 < Net.ssnpp (liftedDetailNet coordEquiv lev e A B hd) :=
  Net.ssnpp_pos_of_allLayersNonzero _ (by omega)
    (liftedDetailNet_allLayersNonzero coordEquiv lev e hA hd)

end Scan

end LipschitzNN
