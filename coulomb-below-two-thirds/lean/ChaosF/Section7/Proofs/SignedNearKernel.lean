module

public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.S7
open ChaosF.Proofs

/-- Subtract the smoother outer force at the splitting radius. Even
without monotonicity of the cutoff profile, separated transition
annuli make the near residual a nonnegative portion of the original
force and supported within half the splitting radius. -/
theorem signed_near_kernel {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d y : ℝ} (hε : 0 < ε) (hd : 0 < d) (hdy : 2*d ≤ y) (x : Pos) :
    let near := outForce χ ζ ε d x - outForce χ ζ ε y x
    (‖near‖ ≤ ‖outForce χ ζ ε d x‖) ∧
      (y/2 ≤ ‖x‖ → near = 0) ∧
      ‖near‖ ≤ if ‖x‖ ≤ y/2 then 25/((d+‖x‖)^2) else 0 := by
  let r := ‖x‖
  let A := χ (r/(d/4))
  let B := χ (r/(y/4))
  have hy : 0 < y := by linarith
  have hd4 : 0 < d/4 := by positivity
  have hy4 : 0 < y/4 := by positivity
  have hA := hχ.range (r/(d/4))
  have hB := hχ.range (r/(y/4))
  have hAB : A ≤ B := by
    by_cases h : r ≤ d/2
    · have hb : r/(y/4) ≤ 1 := (div_le_one hy4).mpr (by linarith)
      have he : B = 1 := hχ.inner _ hb
      exact he ▸ hA.2
    · have ha : 2 ≤ r/(d/4) := (le_div_iff₀ hd4).mpr (by linarith [le_of_not_ge h])
      have he : A = 0 := hχ.outer _ ha
      exact he ▸ hB.1
  have hdiff : outForce χ ζ ε d x-outForce χ ζ ε y x = (B-A) • coreForce ζ ε x := by
    rw [xt_out_factor,xt_out_factor,←sub_smul]
    change (1-A-(1-B)) • coreForce ζ ε x = _
    congr 1
    ring
  have hsmall : ‖outForce χ ζ ε d x-outForce χ ζ ε y x‖ ≤ ‖outForce χ ζ ε d x‖ := by
    rw [hdiff,xt_out_factor,norm_smul,norm_smul]
    change ‖B-A‖ * ‖coreForce ζ ε x‖ ≤ ‖1-A‖ * ‖coreForce ζ ε x‖
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hAB),Real.norm_of_nonneg (sub_nonneg.mpr hA.2)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hB.2 _) (norm_nonneg _)
  have hzero (hx : y/2 ≤ r) : outForce χ ζ ε d x-outForce χ ζ ε y x = 0 := by
    have hb : B = 0 := hχ.outer _ ((le_div_iff₀ hy4).mpr (by linarith))
    have ha : A = 0 := hχ.outer _ ((le_div_iff₀ hd4).mpr (by linarith))
    rw [hdiff,ha,hb,sub_self,zero_smul]
  refine ⟨hsmall,hzero,?_⟩
  change ‖outForce χ ζ ε d x-outForce χ ζ ε y x‖ ≤ if r ≤ y/2 then 25/((d+r)^2) else 0
  by_cases hxy : r ≤ y/2
  · rw [if_pos hxy]
    by_cases hxd : r ≤ d/4
    · have hz := xt_out_zero (ζ:=ζ) (ε:=ε) hχ hd hxd
      have hn : ‖outForce χ ζ ε d x-outForce χ ζ ε y x‖ ≤ (0:ℝ) :=
        hsmall.trans (by rw [hz,norm_zero])
      exact hn.trans (by positivity)
    · have hxr : 0 < r := by linarith [le_of_not_ge hxd]
      refine hsmall.trans ((xt_out_le hχ hζ hε hd x).1.trans ?_)
      change (r^2)⁻¹ ≤ 25/(d+r)^2
      rw [←one_div]
      apply (div_le_div_iff₀ (show 0 < r^2 by positivity) (show 0 < (d+r)^2 by positivity)).mpr
      have hd' : d+r ≤ 5*r := by linarith [le_of_not_ge hxd]
      have he := pow_le_pow_left₀ (show 0 ≤ d+r by positivity) hd' 2
      nlinarith
  · rw [if_neg hxy,hzero (le_of_not_ge hxy),norm_zero]

end ChaosF.S7
