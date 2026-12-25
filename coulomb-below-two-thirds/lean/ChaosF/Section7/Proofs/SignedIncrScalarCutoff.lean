module

public import ChaosF.Section7.Proofs.SignedIncrScalarChain
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.S7
open Set Filter
open scoped ContDiff Topology

/-- Both global scalar derivative bounds of the fixed cutoff, and their
exact vanishing away from the transition interval. -/
theorem signed_incr_scalar_cutoff (c : ℝ → ℝ) (hc : RadialCutoff c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      (‖deriv c x‖ ≤ K ∧ ‖deriv (deriv c) x‖ ≤ K) ∧
      (x < 1 ∨ 2 < x → deriv c x=0 ∧ deriv (deriv c) x=0) := by
  have h₂ : ContDiff ℝ 2 c := hc.smooth.of_le (by norm_num)
  have h₁ : ContDiff ℝ 1 (deriv c) := h₂.deriv'
  have h₀ : ContDiff ℝ 0 (deriv (deriv c)) := h₁.deriv'
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image h₁.continuous.norm).bddAbove
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image h₀.continuous.norm).bddAbove
  let K := max 0 (max A B)
  have hK : 0≤K := le_max_left _ _
  have hflat (x : ℝ) (q : ℝ) (he : c =ᶠ[nhds x] fun _ => q) :
      deriv c x=0 ∧ deriv (deriv c) x=0 := by
    refine ⟨by rw [he.deriv_eq,deriv_const],?_⟩
    have ha : (deriv c) =ᶠ[nhds x] deriv (fun _ => q) := he.deriv
    have hh : deriv (fun _ : ℝ => q) = fun _ => 0 := funext (fun _ => deriv_const _ _)
    rw [ha.deriv_eq,hh,deriv_const]
  have he (x : ℝ) (hx : x<1 ∨ 2<x) : deriv c x=0 ∧ deriv (deriv c) x=0 := by
    rcases hx with hl|hr
    · apply hflat x 1
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact hc.inner y (le_of_lt hy)
    · apply hflat x 0
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact hc.outer y (le_of_lt hy)
  refine ⟨K,hK,fun x => ⟨?_,he x⟩⟩
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · exact ⟨(hA ⟨x,hx,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB ⟨x,hx,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hh : x<1 ∨ 2<x := by
      by_cases hl : x<1
      · exact Or.inl hl
      · exact Or.inr (lt_of_not_ge (fun hr => hx ⟨le_of_not_gt hl,hr⟩))
    rw [(he x hh).1,(he x hh).2,norm_zero]
    exact ⟨hK,hK⟩

end ChaosF.S7
