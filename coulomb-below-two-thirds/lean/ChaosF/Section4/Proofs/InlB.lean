module
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section4.Proofs.InlTests
public import ChaosF.Section4.Proofs.ContactListRestrict
public import ChaosF.Section4.Proofs.ContactPriceRestrict

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem inl_ext_mono {N : ℕ} {Λ Λ' h d a b : ℝ} {Y : ℝ → Fin N → Pos} (hΛ : Λ≤Λ') (hh : 0≤h)
    (H : ExteriorImpulseBounds Λ h d a b Y) : ExteriorImpulseBounds Λ' h d a b Y := by
  obtain ⟨s,h1,h2,h3,R,h4,h5⟩ := H
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hD : 0≤scD N := by unfold scD; positivity
  have hp3 : 0≤likelihoodScale N^(1/3:ℝ) := Real.rpow_nonneg hp _
  refine ⟨s,h1,fun i=>(h2 i).trans (mul_le_mul_of_nonneg_right hΛ (by positivity)),
    h3.trans (mul_le_mul_of_nonneg_right hΛ hh),R,h4.trans (mul_le_mul_of_nonneg_right hΛ hp),
    fun i hi=>(h5 i hi).trans (mul_le_mul_of_nonneg_right hΛ ?_)⟩
  exact mul_nonneg hh (add_nonneg (mul_nonneg hD hp3) (div_nonneg hq (sq_nonneg _)))

theorem inl_data_mono {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (z : Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (C₁ : ℝ) (k₁ : ℕ) (C₂ : ℝ) (k₂ : ℕ) (C₃ : ℝ) (k₃ : ℕ) (C₄ : ℝ) (k₄ : ℕ) (B : ℝ) (M : ℕ)
    (h1 : C₁*logScale N^k₁≤B*logScale N^M) (h2 : C₂*logScale N^k₂≤B*logScale N^M)
    (h3 : C₃*logScale N^k₃≤B*logScale N^M) (h4 : C₄*logScale N^k₄≤B*logScale N^M)
    (H : InlData I E χ back z C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄) : InlData I E χ back z B M B M B M B M := by
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  obtain ⟨⟨D₁,hD₁,p₁⟩,⟨D₂,hD₂,p₂⟩,⟨D₃,hD₃,p₃⟩,p₄⟩ := H
  exact ⟨⟨D₁,hD₁.trans (mul_le_mul_of_nonneg_right h1 hp),contact_prices_restrict I E hE ht hN hh back z _ _ subset_rfl _ _ h1 p₁⟩,
    ⟨D₂,hD₂.trans (mul_le_mul_of_nonneg_right h2 hp),contact_inner_prices_restrict I E hE ht hN hh back z _ _ subset_rfl _ _ h2 p₂⟩,
    ⟨D₃,hD₃.trans (mul_le_mul_of_nonneg_right h3 hp),fun i=>(p₃ i).trans h3⟩,inl_ext_mono h4 hh.le p₄⟩

theorem inl_h_Bker {N : ℕ} (I : Step N) (E : Env) (hh : I.h≠0) (Z : ℝ → Config N) (back : Bool) (i l : Fin N) :
    (∫ u in I.a..I.b,charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖^3)=
      I.h*I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l) := by
  unfold Step.Bker
  rw [show I.h*(charge N/I.h*∫ u in I.a..I.b,(max I.d ‖(I.path E back u (Z (I.from' back) i)).1-
      (I.path E back u (Z (I.from' back) l)).1‖^3)⁻¹)=charge N*∫ u in I.a..I.b,(max I.d ‖(I.path E back u (Z (I.from' back) i)).1-
      (I.path E back u (Z (I.from' back) l)).1‖^3)⁻¹ by field_simp,←intervalIntegral.integral_const_mul]
  rfl

end ChaosF.Proofs
