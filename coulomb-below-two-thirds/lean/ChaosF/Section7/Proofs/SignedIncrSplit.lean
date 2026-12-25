module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- The two endpoint contributions of the exact signed increment.
The second comparison starts at the already displaced left path. -/
theorem signed_incr_split {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (i j : Fin N) :
    let J := Icc L.I.b L.T'
    let W := fun x => F.workAt L.I.a Z x J i j
    let Y := ypos F L false Z i j
    let V := Uhat F L χ Zh Z
    let Y₁ := fun t => Y t + shiftQ F L V Z i j t
    let Y₂ := fun t => Y₁ t - shiftQ F L V Z j i t
    let g := F.mult L.I.a Z i j * F.mark L.I.a Z L.Em i j
    incr F L χ Zh Z i j = g*(W Y₁-W Y) + g*(W Y₂-W Y₁) := by
  dsimp only
  unfold incr Qhat dzQ
  have he : (fun t => ypos F L false Z i j t +
      (shiftQ F L (Uhat F L χ Zh Z) Z i j t - shiftQ F L (Uhat F L χ Zh Z) Z j i t)) =
      (fun t => ypos F L false Z i j t +
        shiftQ F L (Uhat F L χ Zh Z) Z i j t - shiftQ F L (Uhat F L χ Zh Z) Z j i t) := by
    funext t
    abel
  rw [he]
  ring

/-- Neither particle-selection multiplier enlarges a moment envelope. -/
theorem signed_incr_weight_unit {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hP : F.P.Ok) (i j : Fin N) :
    F.mult L.I.a Z i j * F.mark L.I.a Z L.Em i j ∈ Icc (0:ℝ) 1 := by
  have hm := ChaosF.Proofs.cap_mult_unit L.I.a Z hP i j
  have hmk := ChaosF.Proofs.pi_mark_unit L.I.a Z hP L.Em hL.em_mem i j
  exact ⟨mul_nonneg hm.1 hmk.1,mul_le_one₀ hm.2 hmk.1 hmk.2⟩

/-- Multiply each endpoint's first absolute moment by its own cap before
adding. This retains the endpoint-specific displacement in the variance. -/
theorem signed_incr_second_from_split {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (a b A B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcapf : ∀ᵐ x ∂μ, |f x| ≤ a) (hcapg : ∀ᵐ x ∂μ, |g x| ≤ b)
    (hf₁ : (∫ x, |f x| ∂μ) ≤ A) (hg₁ : (∫ x, |g x| ∂μ) ≤ B) :
    (∫ x, (f x+g x)^2 ∂μ) ≤ 2*(a*A+b*B) := by
  have hm : Integrable (fun x => 2*(a*|f x|+b*|g x|)) μ :=
    ((hf.abs.const_mul a).add (hg.abs.const_mul b)).const_mul 2
  have hpt : ∀ᵐ x ∂μ, (f x+g x)^2 ≤ 2*(a*|f x|+b*|g x|) := by
    filter_upwards [hcapf,hcapg] with x hx hy
    have hf' := mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))
    have hg' := mul_le_mul_of_nonneg_right hy (abs_nonneg (g x))
    have hff : (f x)^2 ≤ a*|f x| := by
      rwa [←pow_two, sq_abs] at hf'
    have hgg : (g x)^2 ≤ b*|g x| := by
      rwa [←pow_two, sq_abs] at hg'
    nlinarith [sq_nonneg (f x-g x)]
  have hs : Integrable (fun x => (f x+g x)^2) μ := by
    refine hm.mono' ((hf.aestronglyMeasurable.add hg.aestronglyMeasurable).pow 2) ?_
    filter_upwards [hpt] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x+g x))] using hx
  calc
    _ ≤ ∫ x, 2*(a*|f x|+b*|g x|) ∂μ := integral_mono_ae hs hm hpt
    _ = 2*(a*(∫ x, |f x| ∂μ)+b*(∫ x, |g x| ∂μ)) := by
      rw [integral_const_mul,integral_add (hf.abs.const_mul a) (hg.abs.const_mul b),
        integral_const_mul,integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hf₁ ha) (mul_le_mul_of_nonneg_left hg₁ hb)) (by norm_num)

end ChaosF.S7
