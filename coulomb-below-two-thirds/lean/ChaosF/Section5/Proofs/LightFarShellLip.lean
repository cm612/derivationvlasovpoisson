module
public import ChaosF.Section5.Proofs.LightFarShells
public import ChaosF.Section7.Proofs.OutFarLip

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Uniform modulus of the compact far shell, using the already
checked exterior-cutoff modulus. The cutoff core does not enter
this estimate at all once ε≤h/4. -/
theorem light_far_shell_lip {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ ζ : ℝ→ℝ,Cutoff ζ→∀ ε h : ℝ,0<ε→0<h→ε≤h/4→
      ∀ k : ℕ,h≤lightFarRadius k→∀ x x' : Pos,
        ‖x-x'‖≤lightFarRadius k/4→
        ‖lightFarShell χ (coreForce ζ ε) h k x-lightFarShell χ (coreForce ζ ε) h k x'‖≤
          C*‖x-x'‖/(lightFarRadius k)^3 := by
  obtain ⟨D,hD,hLip⟩ := out_far_lip hχ
  refine ⟨2*D,by positivity,?_⟩
  intro ζ hζ ε h hε hh hεh k hy x x' hxx
  let y := lightFarRadius k
  let r := max h (lightFarRadius (k+1))
  have hy0 : 0<y := hh.trans_le hy
  have hr0 : 0<r := hh.trans_le (le_max_left _ _)
  have hr : y/2≤r := by unfold r y; rw [←light_far_radius_succ]; exact le_max_right _ _
  have h1 : ε≤4*y/16 := by linarith
  have h2 : ε≤4*r/16 := by linarith [le_max_left h (lightFarRadius (k+1))]
  have hxy : ‖x-x'‖≤4*y/8 := by linarith
  have hxr : ‖x-x'‖≤4*r/8 := by linarith
  have he (v : Pos) : lightFarShell χ (coreForce ζ ε) h k v=
      outForce χ ζ ε (4*r) v-outForce χ ζ ε (4*y) v := by
    unfold lightFarShell outForce r y
    rw [max_eq_right hy]
    rw [show (4*max h (lightFarRadius (k+1)))/4=max h (lightFarRadius (k+1)) by ring,
      show (4*lightFarRadius k)/4=lightFarRadius k by ring]
    abel
  rw [he,he,show outForce χ ζ ε (4*r) x-outForce χ ζ ε (4*y) x-
      (outForce χ ζ ε (4*r) x'-outForce χ ζ ε (4*y) x')=
      (outForce χ ζ ε (4*r) x-outForce χ ζ ε (4*r) x')-
      (outForce χ ζ ε (4*y) x-outForce χ ζ ε (4*y) x') by abel]
  refine (norm_sub_le _ _).trans (add_le_add (hLip ζ hζ ε (4*r) hε h2 x x' hxr)
    (hLip ζ hζ ε (4*y) hε h1 x x' hxy) |>.trans ?_)
  have hnum : 0≤D*‖x-x'‖ := by positivity
  have hrr : y^3≤(4*r)^3 := pow_le_pow_left₀ hy0.le (by linarith) 3
  have hyy : y^3≤(4*y)^3 := pow_le_pow_left₀ hy0.le (by linarith) 3
  calc
    _ ≤ D*‖x-x'‖/y^3+D*‖x-x'‖/y^3 :=
      add_le_add (div_le_div_of_nonneg_left hnum (by positivity) hrr)
        (div_le_div_of_nonneg_left hnum (by positivity) hyy)
    _ = _ := by ring

end ChaosF.Proofs
