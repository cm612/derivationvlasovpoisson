module

public import RieszChaos.ProofsB.InfoGram.ShortFieldParameter
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiate the exact log-characteristic identity -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- Along the reference trajectory the field difference vanishes at
the reference parameter, so its derivative is the sole contribution
to the score equation. The time integral is on the actual observation
interval. -/
theorem infoGram_log_parameter_integral {t a : ℝ} (ht : 0≤t)
    (L₀ L : ℝ→ℝ) (b₀ : ℝ) (hL₀ : HasDerivAt L₀ b₀ a)
    (Ψ E Ψ' E' : ℝ→ℝ→Pos)
    (hE : ∀ s∈Ioc 0 t,E a s=0)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Ioc 0 t))
    {U : Set ℝ} (hU : U∈𝓝 a)
    (hΨ : ∀ s∈Ioc 0 t,∀ η∈U,HasDerivAt (fun η' => Ψ η' s) (Ψ' η s) η)
    (hE' : ∀ s∈Ioc 0 t,∀ η∈U,HasDerivAt (fun η' => E η' s) (E' η s) η)
    (hMeas : ∀ η∈U,AEStronglyMeasurable (fun s=>inner ℝ (Ψ η s) (E η s))
      (volume.restrict (Ioc 0 t)))
    (hDMeas : AEStronglyMeasurable (fun s=>inner ℝ (Ψ a s) (E' a s))
      (volume.restrict (Ioc 0 t)))
    (hbound : ∀ s∈Ioc 0 t,∀ η∈U,
      |inner ℝ (Ψ' η s) (E η s)+inner ℝ (Ψ η s) (E' η s)| ≤ A s)
    (hL : ∀ η∈U,L η=L₀ η+∫ s in (0:ℝ)..t,inner ℝ (Ψ η s) (E η s)) :
    HasDerivAt L (b₀+∫ s in (0:ℝ)..t,inner ℝ (Ψ a s) (E' a s)) a := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let J (η s : ℝ) := inner ℝ (Ψ η s) (E η s)
  let J' (η s : ℝ) := inner ℝ (Ψ' η s) (E η s)+inner ℝ (Ψ η s) (E' η s)
  have hμ : ∀ᵐ s ∂μ,s∈Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hz : J a=ᵐ[μ] fun _=>0 := hμ.mono fun s hs=>by simp only [J,hE s hs,inner_zero_right]
  have hj : Integrable (J a) μ := (integrable_const 0).congr hz.symm
  have hη : ∀ᶠ η in 𝓝 a,AEStronglyMeasurable (J η) μ := Filter.Eventually.mono (show ∀ᶠ η in 𝓝 a, η∈U from hU) hMeas
  have he : J' a=ᵐ[μ] fun s=>inner ℝ (Ψ a s) (E' a s) :=
    hμ.mono fun s hs=>by simp only [J',hE s hs,inner_zero_right,zero_add]
  have hj' : AEStronglyMeasurable (J' a) μ := hDMeas.congr he.symm
  have hb : ∀ᵐ s ∂μ,∀ η∈U, ‖J' η s‖≤A s :=
    hμ.mono fun s hs η hη=>by simpa only [Real.norm_eq_abs,J'] using hbound s hs η hη
  have hD : ∀ᵐ s ∂μ,∀ η∈U, HasDerivAt (fun η'=>J η' s) (J' η s) η :=
    hμ.mono fun s hs η hη=>by
      simpa only [J,J',add_comm] using (hΨ s hs η hη).inner ℝ (hE' s hs η hη)
  have HD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hη hj hj' hb hA hD).2
  rw [intervalIntegral.integral_of_le ht, ← integral_congr_ae he]
  refine (hL₀.add HD).congr_of_eventuallyEq ?_
  filter_upwards [hU] with η hη
  change L η = L₀ η + (∫ s, J η s ∂μ)
  simpa only [J,μ,intervalIntegral.integral_of_le ht] using hL η hη

end RieszChaos.ProofsB
