module
public import RieszChaos.ProofsB.InfoData.PerturbUniformBracket
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff

/-- On a sufficiently short common interval the inverse bracket
comparison is close to one, which closes an invariant weighted
Picard ball without a constant-dependent circular force bound. -/
theorem w1_small_inverse_bracket {T R : ℝ} (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40)
    (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase)
    (hE : ∀ r∈Icc (-T) T,∀ x,‖E r x‖≤R) (hφ : IsTimeDepFlow (vlasovField E) φ) :
    ∀ t∈Icc (-T) T,∀ z,japaneseBracket z≤(21/20:ℝ)*japaneseBracket (φ 0 t z) := by
  intro t ht z
  let y := φ 0 t z
  let γ := fun r=>φ r t z
  have h0 : (0:ℝ)∈Icc (-T) T := ⟨by linarith,hT⟩
  have hy : 1≤japaneseBracket y := (le_max_left _ _).trans (w1_jb_norm_comparison y).1
  have hy' : ‖y‖≤japaneseBracket y := (le_max_right _ _).trans (w1_jb_norm_comparison y).1
  have hRadius (u : ℝ) (hu : u∈Icc (-T) T) : ‖γ u‖≤10*japaneseBracket y := by
    have H := norm_le_vlasovRadius (γ:=γ) (g:=fun u=>E u (γ u).1)
      hT hR (fun u _=>hφ.deriv t z u) (fun u hu=>hE u hu _) h0 hu (le_rfl : ‖y‖≤‖y‖)
    refine H.trans ?_
    unfold vlasovRadius
    have h2 : T*‖y‖≤‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hT1
    have h3 : T*(T*R)≤1 := (mul_le_of_le_one_left (mul_nonneg hT hR) hT1).trans (by linarith)
    nlinarith [h2,h3]
  have hdisp := norm_sub_le_of_vlasov (γ:=γ) (g:=fun u=>E u (γ u).1)
    hR (by positivity : 0≤10*japaneseBracket y) (fun u _=>hφ.deriv t z u)
    (fun u hu=>hE u hu _) hRadius h0 ht
  have hdisp' : ‖z-y‖≤(10*japaneseBracket y+R)*|t| := by
    dsimp [γ] at hdisp
    rw [hφ.self,sub_zero] at hdisp
    exact hdisp
  have hdelta : ‖japaneseBracket z-japaneseBracket y‖≤2*‖z-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>w1_jb_smooth.differentiable (by simp) z)
      (fun z _=>w1_jb_fderiv_bound z) (mem_univ _) (mem_univ _)
  have htime : |t|≤T := abs_le.mpr ht
  have hH : 0≤10*japaneseBracket y+R := by positivity
  have H := hdisp'.trans (mul_le_mul_of_nonneg_left htime hH)
  have hRj : R≤R*japaneseBracket y := le_mul_of_one_le_right hR hy
  have H' : ‖z-y‖≤(10+R)*T*japaneseBracket y := by
    nlinarith [mul_le_mul_of_nonneg_right hRj hT]
  rw [Real.norm_eq_abs] at hdelta
  have H'' := mul_le_mul_of_nonneg_right hsmall (japaneseBracket_pos y).le
  nlinarith [le_abs_self (japaneseBracket z-japaneseBracket y)]

theorem w1_small_inverse_weight {T R : ℝ} (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40)
    (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase)
    (hE : ∀ r∈Icc (-T) T,∀ x,‖E r x‖≤R) (hφ : IsTimeDepFlow (vlasovField E) φ) :
    ∀ t∈Icc (-T) T,∀ z,w1PhaseWeight (φ 0 t z)≤2*w1PhaseWeight z := by
  intro t ht z
  have H := pow_le_pow_left₀ (japaneseBracket_pos z).le
    (w1_small_inverse_bracket hT hT1 hR hRT hsmall E φ hE hφ t ht z) 10
  have H' : japaneseBracket z^10≤2*japaneseBracket (φ 0 t z)^10 :=
    (by simpa only [mul_pow] using H : japaneseBracket z^10≤(21/20:ℝ)^10*japaneseBracket (φ 0 t z)^10).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  unfold w1PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos _) _) (pow_pos (japaneseBracket_pos _) _),one_mul]
  exact H'

end RieszChaos.ProofsB
