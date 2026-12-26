import ScannerLiftSSNP
import ScannerCertificates

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace IActNet

lemma IFineBoundOne.one_le : {α : Type} → {iα : Fintype α} → {β : Type}
    → {iβ : Fintype β} → {net : IActNet α iα β iβ} → {prev : Finset (Finset α)}
    → {g : ℝ} → IFineBoundOne net prev g → 1 ≤ g
  | _, _, _, _, _, _, _, .id _ _ _ => le_refl 1
  | _, _, _, _, _, _, _, .relu _ _ _ g₁ g₂ hg₁ hg₂ _ _ => by
      nlinarith

lemma IFineBoundOne.mono_prev {α : Type} {iα : Fintype α} {β : Type}
    {iβ : Fintype β} {net : IActNet α iα β iβ}
    {prev₁ prev₂ : Finset (Finset α)} {g : ℝ}
    (hsub : prev₁ ⊆ prev₂) (h : IFineBoundOne net prev₂ g) :
    IFineBoundOne net prev₁ g := by
  induction h with
  | id α iα prev => exact IFineBoundOne.id α iα prev₁
  | @relu α β μ iα iμ iβ L rest prev g₁ g₂ hg₁ hg₂ hL hRest ih =>
      exact IFineBoundOne.relu L rest prev₁ g₁ g₂ hg₁ hg₂
        (fun S T hS hT => hL S T hS (hsub hT)) hRest

lemma IFineBoundOne.comp : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β}
    → {γ : Type} → {iγ : Fintype γ} →
    (a : IActNet α iα β iβ) → (b : IActNet β iβ γ iγ) →
    (prev : Finset (Finset α)) → {g₁ g₂ : ℝ} →
    IFineBoundOne a prev g₁ →
    IFineBoundOne b (IActNet.tailFamily a prev) g₂ →
    IFineBoundOne (IActNet.comp a b) prev (g₁ * g₂)
  | α, iα, _, _, γ, iγ, .id _ _, b, prev, g₁, g₂, h₁, h₂ => by
      cases h₁ with
      | id _ _ _ =>
          simpa [IActNet.comp, IActNet.tailFamily] using h₂
  | α, iα, _, _, γ, iγ, .relu _ iμ _ L rest, b, prev, g₁, g₂, h₁, h₂ => by
      cases h₁ with
      | @relu _ _ _ _ _ _ L' rest' prev' gL gR hgL hgR hL hRest =>
          have hIh := IFineBoundOne.comp (g₁ := gR) (g₂ := g₂) rest b (iAdmissibleSets L) hRest h₂
          have hprod : 1 ≤ gR * g₂ := by nlinarith [IFineBoundOne.one_le hRest, IFineBoundOne.one_le h₂]
          have hres := IFineBoundOne.relu L (IActNet.comp rest b)
            prev gL (gR * g₂) hgL hprod hL hIh
          convert hres using 1
          ring

lemma IFineBoundOne.append : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β}
    → {γ : Type} → (iγ : Fintype γ) →
    (net : IActNet α iα β iβ) → (A : ILayer β γ) →
    (prev : Finset (Finset α)) → {g₁ g₂ : ℝ} →
    IFineBoundOne net prev g₁ →
    IBoundOn A (IActNet.tailFamily net prev) g₂ →
    1 ≤ g₂ →
    IFineBoundOne (IActNet.append net iγ A) prev (g₁ * g₂)
  | α, iα, _, _, γ, iγ, .id _ _, A, prev, g₁, g₂, h₁, hA, hg₂ => by
      cases h₁ with
      | id _ _ _ =>
          have hrel := IFineBoundOne.relu (α := α) A (IActNet.id γ iγ) prev g₂ 1
            hg₂ (by norm_num) (by simpa [IActNet.tailFamily] using hA)
            (IFineBoundOne.id γ iγ (iAdmissibleSets A))
          simpa [IActNet.append] using hrel
  | α, iα, _, _, γ, iγ, .relu _ iμ _ L rest, A, prev, g₁, g₂, h₁, hA, hg₂ => by
      cases h₁ with
      | @relu _ _ _ _ _ _ L' rest' prev' gL gR hgL hgR hL hRest =>
          have hIh := IFineBoundOne.append (g₁ := gR) (g₂ := g₂) iγ rest A (iAdmissibleSets L) hRest hA hg₂
          have hprod : 1 ≤ gR * g₂ := by nlinarith [IFineBoundOne.one_le hRest, hg₂]
          have hres := IFineBoundOne.relu L (IActNet.append rest iγ A)
            prev gL (gR * g₂) hgL hprod hL hIh
          convert hres using 1
          ring

lemma IFineBoundOne.prefixLayer {α β γ : Type} {iα : Fintype α} {iβ : Fintype β}
    {iγ : Fintype γ} (L : ILayer α β) (net : IActNet β iβ γ iγ)
    {prev : Finset (Finset α)} (hprev : prev.Nonempty) {g₀ g : ℝ}
    (hg₀ : 1 ≤ g₀) (hL : IBoundOn L prev g₀)
    (hLuniv : iAdmissibleSets L = Finset.univ)
    (hnet : IFineBoundOne net (Finset.univ : Finset (Finset β)) g) :
    IFineBoundOne (Scan.prefixLayer iα iβ iγ L net) prev (g₀ * g) := by
  classical
  cases net with
  | id β iβ =>
      cases hnet with
      | id _ _ _ =>
          simpa using
            (IFineBoundOne.relu (α := α) L (IActNet.id β iβ) prev g₀ 1 hg₀
              (by norm_num) hL (IFineBoundOne.id β iβ (iAdmissibleSets L)))
  | @relu β δ γ iβ iδ iγ L2 rest =>
      cases hnet with
      | @relu _ _ _ _ _ _ L2' rest' _ g₂ gRest hg₂ hgRest hL2 hRest =>
          have hcomp : IBoundOn (ILayer.comp L2 L) prev (g₂ * g₀) := by
            intro S T hS hT
            have hS₂ : IAdmissible L2 S := IAdmissible.of_comp L2 L hS
            have h₂ : iSubmatrixNorm L2 S Finset.univ ≤ g₂ :=
              hL2 S Finset.univ hS₂ (Finset.mem_univ _)
            have hTadm : IAdmissible L Finset.univ := by
              rw [← mem_iAdmissibleSets, hLuniv]
              exact Finset.mem_univ _
            have h₁ : iSubmatrixNorm L Finset.univ T ≤ g₀ :=
              hL Finset.univ T hTadm hT
            exact iSubmatrixNorm_comp_le L2 L S T (by linarith) (by linarith)
              h₂ h₁
          have hRest' := IFineBoundOne.mono_prev
            (Scan.iAdmissibleSets_comp_subset L2 L) hRest
          have hprod : 1 ≤ g₂ * g₀ := by nlinarith [hg₂, hg₀]
          have hres := IFineBoundOne.relu (α := α) (ILayer.comp L2 L) rest prev
            (g₂ * g₀) gRest hprod (IFineBoundOne.one_le hRest) hcomp hRest'
          convert hres using 1
          ring

end IActNet

end LipschitzNN
