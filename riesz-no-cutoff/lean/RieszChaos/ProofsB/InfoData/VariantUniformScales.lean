module
public import RieszChaos.ProofsB.InfoData.VariantActiveCaps
public import RieszChaos.ProofsB.InfoData.VariantCommonSelection

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- Pick the physical frequency multiplier and the common observation
horizon before L. The normalized score error, crossing geometry margins,
short propagator and nonlinear uniqueness constraints are all uniform. -/
theorem w1_variant_uniform_scales {θ τ R K U A Qstab C₁ : ℝ}
    (hθ : 0<θ) (hθ' : θ<1/100) (hτ : 0<τ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hQstab : 0 ≤ Qstab) (hC₁ : 0 ≤ C₁)
    (hUτ : U*τ ≤ θ/16) :
    ∃ L₀ τ₁ : ℝ,1 ≤ L₀ ∧ 0<τ₁ ∧ τ₁ ≤ τ ∧
      ∀ L : ℝ,1 ≤ L  →  
      let ℓ := L₀*L
      let T := τ₁/ℓ
      let E := θ/8
      let B := w1VariantScoreCap ℓ U τ
      let Q := B*(w1VariantSpatialCap A*(4*Real.pi)+2+R)
      1 ≤ ℓ ∧ 0 < T ∧ T ≤ τ/ℓ ∧ T ≤ 1 ∧
      U/ℓ+U*τ ≤ E ∧ 8*Real.pi ≤ ℓ*(2*(1/32:ℝ)) ∧
      2*R*T<θ ∧ 2*E+2*ℓ*R*T<θ ∧ 2*(1+E)*R*T ≤ 1/128 ∧
      Q*Real.exp (Q*T)*T ≤ 1/2 ∧
      Qstab*A*((3+3*C₁)*ℓ)*Real.exp ((1+K*ℓ)*T)*T ≤ 1/2 := by
  let L₀ := max 1 (max (16*U/θ) (128*Real.pi))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
  let Q₁ := (1+U+U*τ)*(w1VariantSpatialCap A*(4*Real.pi)+2+R)
  let Q₂ := Qstab*A*(3+3*C₁)*Real.exp (1+K)
  have hQ₁ : 0 ≤ Q₁ := by unfold Q₁; have := (w1_variant_spatial_cap_pos hA).le; positivity
  have hQ₂ : 0 ≤ Q₂ := by unfold Q₂; positivity
  let τ₁ := min τ (min 1 (min (θ/(16*(R+1))) (min (1/(512*(1+θ/8)*(R+1)))
    (min (1/(2*(Q₁+1)*Real.exp Q₁)) (1/(2*(Q₂+1)))))))
  have hτ₁ : 0<τ₁ := by unfold τ₁; repeat' apply lt_min <;> positivity
  have hττ : τ₁ ≤ τ := min_le_left _ _
  have hτone : τ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hτR : τ₁ ≤ θ/(16*(R+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτE : τ₁ ≤ 1/(512*(1+θ/8)*(R+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτQ : τ₁ ≤ 1/(2*(Q₁+1)*Real.exp Q₁) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hτS : τ₁ ≤ 1/(2*(Q₂+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨L₀,τ₁,hL₀,hτ₁,hττ,?_⟩
  intro L hL ℓ T E B Q
  have hℓ : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le hL₀ hL
  have hℓp : 0<ℓ := zero_lt_one.trans_le hℓ
  have hℓ₀ : L₀ ≤ ℓ := le_mul_of_one_le_right hL₀p.le hL
  have hT : 0 < T := div_pos hτ₁ hℓp
  have hTτ : T ≤ τ₁ := div_le_self hτ₁.le hℓ
  have hTT : T ≤ τ/ℓ := div_le_div_of_nonneg_right hττ hℓp.le
  have hT1 : T ≤ 1 := hTτ.trans hτone
  have hℓT : ℓ*T=τ₁ := by dsimp [T]; field_simp
  have hUL₀ : 16*U/θ ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hUL : U/ℓ ≤ θ/16 := by
    apply (div_le_iff₀ hℓp).2
    have H := (div_le_iff₀ hθ).mp (hUL₀.trans hℓ₀)
    nlinarith
  have hE : U/ℓ+U*τ ≤ E := by dsimp [E]; linarith
  have hlen : 8*Real.pi ≤ ℓ*(2*(1/32:ℝ)) := by
    have H : 128*Real.pi ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
    linarith [H.trans hℓ₀]
  have hRτ : 2*R*τ₁ ≤ θ/8 := by
    have H := (le_div_iff₀ (by positivity : 0 < 16*(R+1))).mp hτR
    nlinarith only [H,hτ₁.le]
  have hRT : 2*R*T ≤ θ/8 := (mul_le_mul_of_nonneg_left hTτ (by positivity : 0 ≤ 2*R)).trans hRτ
  have hRℓT : 2*ℓ*R*T ≤ θ/8 := by
    calc
      _=2*R*(ℓ*T) := by ring
      _ ≤ _ := hℓT ▸ hRτ
  have hET : 2*(1+E)*R*T ≤ 1/128 := by
    have HH := (le_div_iff₀ (by positivity : 0 < 512*(1+θ/8)*(R+1))).mp hτE
    have hE0 : 0 ≤ 1+E := by dsimp [E]; positivity
    have H := mul_le_mul_of_nonneg_left hTτ (show 0 ≤ 2*(1+E)*R by positivity)
    dsimp [E] at H hE0 ⊢
    nlinarith only [HH,H,mul_nonneg hτ₁.le hE0]
  have hQ : 0 ≤ Q := by dsimp [Q,B,w1VariantScoreCap]; have := (w1_variant_spatial_cap_pos hA).le; positivity
  have hBQ : B ≤ (1+U+U*τ)*ℓ := by
    dsimp [B,w1VariantScoreCap]
    nlinarith only [mul_le_mul_of_nonneg_left hℓ hU]
  have hQQ : Q ≤ Q₁*ℓ := by
    dsimp [Q,Q₁]
    have H := mul_le_mul_of_nonneg_right hBQ (show 0 ≤ w1VariantSpatialCap A*(4*Real.pi)+2+R by have := (w1_variant_spatial_cap_pos hA).le; positivity)
    nlinarith
  have hQT : Q*T ≤ Q₁*τ₁ := by
    calc
      _ ≤ (Q₁*ℓ)*T := mul_le_mul_of_nonneg_right hQQ hT.le
      _=Q₁*τ₁ := by rw [mul_assoc,hℓT]
  have hQT' : Q*T ≤ Q₁ := hQT.trans (mul_le_of_le_one_right hQ₁ hτone)
  have hprop : Q*Real.exp (Q*T)*T ≤ 1/2 := by
    have H := mul_le_mul (hQT) (Real.exp_le_exp.mpr hQT') (Real.exp_nonneg _) (mul_nonneg hQ₁ hτ₁.le)
    have H' := (le_div_iff₀ (by positivity : 0 < 2*(Q₁+1)*Real.exp Q₁)).mp hτQ
    have H'' := mul_nonneg hτ₁.le (Real.exp_nonneg Q₁)
    nlinarith only [H,H',H'']
  have hKt : (1+K*ℓ)*T ≤ 1+K := by
    have H := mul_le_mul_of_nonneg_left hτone hK
    calc
      _=T+K*(ℓ*T) := by ring
      _≤_ := by rw [hℓT]; linarith
  have hstab : Qstab*A*((3+3*C₁)*ℓ)*Real.exp ((1+K*ℓ)*T)*T ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt)
      (show 0 ≤ Qstab*A*(3+3*C₁)*τ₁ by positivity)
    have H' : Q₂*τ₁ ≤ 1/2 := by
      have H'' := (le_div_iff₀ (by positivity : 0 < 2*(Q₂+1))).mp hτS
      nlinarith only [H'',hτ₁.le]
    calc
      _=Qstab*A*(3+3*C₁)*(ℓ*T)*Real.exp ((1+K*ℓ)*T) := by ring
      _ ≤ Q₂*τ₁ := by rw [hℓT]; unfold Q₂; nlinarith only [H]
      _ ≤ _ := H'
  exact ⟨hℓ,hT,hTT,hT1,hE,hlen,by linarith [hRT],by dsimp [E]; linarith [hRℓT],hET,hprop,hstab⟩

end RieszChaos.ProofsB
