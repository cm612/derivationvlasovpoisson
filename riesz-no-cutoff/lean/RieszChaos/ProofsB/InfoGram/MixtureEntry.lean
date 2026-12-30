module

public import RieszChaos.ProofsB.InfoGram.Mixture

/-! # Entrywise control of the optional mixture in the information matrices -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter

/-- Multiplying both scores by the mixture's chain-rule weight changes their
weighted Gram entry by at most twice the mixture fraction times a uniform
bound on the score product. -/
theorem infoGram_mixture_entry (f W u v : Phase → ℝ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hB : 0 ≤ B)
    (hf : Integrable f) (hW : Integrable W) (hf₁ : ∫ z, f z = 1)
    (hW₁ : ∫ z, W z = 1)
    (hpos : ∀ᵐ z : Phase, 0 ≤ f z ∧ 0 ≤ W z ∧ 0 < (1-δ)*f z+δ*W z)
    (hbound : ∀ᵐ z : Phase, |u z * v z| ≤ B) :
    let q : Phase → ℝ := fun z => (1-δ)*f z + δ*W z
    let w : Phase → ℝ := fun z => ((1-δ)*f z)/q z
    Integrable (fun z => u z*v z*f z) →
    Integrable (fun z => u z*v z*w z^2*q z) →
    |(∫ z, u z*v z*f z) - ∫ z, u z*v z*w z^2*q z| ≤ 2*δ*B := by
  dsimp only
  intro hu hv
  rw [← integral_sub hu hv]
  apply abs_integral_le_integral_abs.trans
  have hid : Integrable (fun z => (B*δ)*(f z+W z)) := (hf.add hW).const_mul _
  calc
    _ ≤ ∫ z, (B*δ)*(f z+W z) := by
      apply integral_mono_ae (hu.sub hv).abs hid
      filter_upwards [hpos,hbound] with z hz hbez
      let q := (1-δ)*f z+δ*W z
      let w := ((1-δ)*f z)/q
      have h := infoGram_mixture_weight δ (f z) (W z) hδ hδ' hz.1 hz.2.1 hz.2.2
      change 0 ≤ f z-w^2*q ∧ f z-w^2*q ≤ δ*(f z+W z) at h
      change |u z*v z*f z-u z*v z*w^2*q| ≤ _
      rw [show u z*v z*f z-u z*v z*w^2*q = (u z*v z)*(f z-w^2*q) by ring,
        abs_mul, abs_of_nonneg h.1]
      calc
        _ ≤ B*(f z-w^2*q) := mul_le_mul_of_nonneg_right hbez h.1
        _ ≤ B*(δ*(f z+W z)) := mul_le_mul_of_nonneg_left h.2 hB
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_add hf hW, hf₁, hW₁]; ring

end RieszChaos
