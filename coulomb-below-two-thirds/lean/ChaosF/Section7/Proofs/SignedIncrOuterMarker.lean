module
public import ChaosF.Section7.Proofs.SignedIncrMarkerProduct
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales

@[expose] public section
namespace ChaosF.S7
open Set Filter S6

/-- The outer marker is supported in a launch window of four marker
radii. This pays the square of that window in the replacement error. -/
theorem signed_incr_outer_marker_window {F : Pred} {N : ℕ} (L : Restart N)
    {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer) (hN : 1 ≤ N) :
    ∀ t, L.Em t≠0 → |t-L.I.a| ≤ 4*hMark N := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh : L.I.h ≤ hMark N := by
    rw [ho.1,hMark]
    apply le_mul_of_one_le_left
    · unfold sch1 powScale; positivity
    · unfold powScale
      exact Real.one_le_rpow hx (by norm_num [eta])
  have hl := hL.len.trans hh
  intro t ht
  have hwin : L.I.a-3*hMark N ≤ t ∧ t ≤ L.I.b+3*hMark N := by
    constructor
    · by_contra! he
      exact ht (hL.em_zero t (Or.inl (by simpa only [ho.2.2.2] using he)))
    · by_contra! he
      exact ht (hL.em_zero t (Or.inr (by simpa only [ho.2.2.2] using he)))
  have hMark₀ : 0 ≤ hMark N := by unfold hMark sch1 powScale; positivity
  exact abs_le.mpr ⟨by linarith [hwin.1],by linarith [hwin.2]⟩

/-- A logarithmic number of marker factors does not consume the
second-order fine-scale cancellation gain. -/
theorem signed_incr_marker_square_scale (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      C*logScale N^m*(hMark N)^2  ≤  (scRho N/scRf N)^2 := by
  obtain ⟨N₀,hh⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.280912 1 m (by norm_num) (by norm_num))
  refine ⟨max N₀ 2,?_⟩
  intro N hN
  let x : ℝ := N
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  have hM : hMark N=x^(-0.204288:ℝ) := by
    unfold hMark sch1 powScale
    rw [←Real.rpow_add hx]
    norm_num [eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hs : C*logScale N^m*x^(-0.280912:ℝ) ≤ 1 := hh N (by omega)
  rw [hM,hR,hρ,←Real.rpow_sub hx,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le]
  have h₁ : (-0.204288:ℝ)*(2:ℕ)=-0.280912 + -0.127664 := by norm_num
  have h₂ : ((-0.565751:ℝ) - -0.501919)*(2:ℕ) = -0.127664 := by norm_num
  rw [h₁,h₂,Real.rpow_add hx,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (one_mul _)

end ChaosF.S7
