module

public import RieszChaos.Information.PosteriorDefs

/-! # The pointwise score weight in the optional reference mixture -/

@[expose] public section
namespace RieszChaos

/-- For mixture fraction `δ`, the remaining score mass is nonnegative
and costs at most `δ * (f + W)`. This estimate does not require a lower
bound on the component densities separately. -/
theorem infoGram_mixture_weight (δ f W : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hf : 0 ≤ f) (hW : 0 ≤ W)
    (hq : 0 < (1 - δ)*f + δ*W) :
    let q := (1 - δ)*f + δ*W
    let w := ((1 - δ)*f)/q
    0 ≤ f - w^2*q ∧ f - w^2*q ≤ δ*(f+W) := by
  dsimp only
  set A := (1 - δ)*f
  set B := δ*W
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hδ') hf
  have hB : 0 ≤ B := mul_nonneg hδ hW
  have hq' : 0 < A+B := hq
  have hw : A/(A+B) ≤ 1 := (div_le_one hq').mpr (le_add_of_nonneg_right hB)
  have hw₀ : 0 ≤ A/(A+B) := div_nonneg hA hq'.le
  have h0 : f - (A/(A+B))^2*(A+B) = δ*f + (A/(A+B))*B := by
    have he : f-A = δ*f := by dsimp [A]; ring
    calc
      _ = f - A/(A+B)*A := by field_simp
      _ = (f-A) + A/(A+B)*B := by field_simp; ring
      _ = _ := by rw [he]
  rw [h0]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ δ*f + B := add_le_add_right (mul_le_of_le_one_left hB hw) _
    _ = _ := by dsimp [B]; ring

end RieszChaos
