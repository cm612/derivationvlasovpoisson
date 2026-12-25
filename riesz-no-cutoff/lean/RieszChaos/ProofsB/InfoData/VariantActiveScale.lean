module
public import RieszChaos.ProofsB.InfoData.VariantActiveCaps
public import RieszChaos.ProofsB.InfoData.VariantMeshQuarter

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Metric CoulombCutoff
open scoped NNReal Topology

/-- The actual normalized oscillatory score estimate follows directly
from the profile's checked perturbative score cap. -/
theorem w1_variant_active_normalized_score {M ell m N : ℕ} {a T L R K U A c KL τ : ℝ}
    {W : ℕ → ℕ → ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {B : Phase → ℝ} {h : Fin ell → Phase → ℝ}
    (P : W1VariantActiveFamily M ell m a T L R K U A c KL τ W α ρ χ B h)
    (hL : 0 < L) (hN : 2 ≤ N) {η : ParameterSpace ell} (hη : η∈doubledParameterBox a ell)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) :
    ‖L⁻¹ • velocityScore (variantDatumProfile (P.x η) N) t z-Real.cos (L*z.2 0) • infoGram_axis‖
      ≤ U/L+U*τ := by
  have H := P.osc N hN η hη t ht z
  have he : L⁻¹ • ((L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)) =
      Real.cos (L*z.2 0) • infoGram_axis := by
    rw [smul_smul,←mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
    rfl
  rw [←he,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hL.le)).trans_eq (by field_simp)

/-- Uniformly bounded scalar remainder cost is swallowed by the
logarithmic crossing gain on the fixed mid-strip, for all active
blocks and all frozen parameters. -/
theorem w1_variant_active_remainder_eventually (G₀ L T Q C4 Fg : ℝ)
    (hG₀ : 0 < G₀) (hL : 0 < L) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop,∀ t∈fixedMidTimeInterval T,
      (Fg*tbW^2/64)^2 * (((C4*Real.exp (Q*T))^2+2*C4*(C4*Real.exp (Q*T)))*t^2)^2
        ≤ G₀*L^2*t*Real.log (N:ℝ)/4 := by
  let B := (Fg*tbW^2/64)^2 * (((C4*Real.exp (Q*T))^2+2*C4*(C4*Real.exp (Q*T)))*T^2)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 < G₀*L^2*(T/2) := by positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  filter_upwards [hlog.eventually_ge_atTop (4*B/(G₀*L^2*(T/2))),eventually_ge_atTop (2:ℕ)] with N hN hN2
  intro t ht
  have ht0 : 0 < t := (by positivity : 0 < T/2).trans_le ht.1
  have hlogN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have h1 : t^2 ≤ T^2 := pow_le_pow_left₀ ht0.le ht.2 2
  have h2 : (t^2)^2 ≤ (T^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have H : 4*B ≤ G₀*L^2*(T/2)*Real.log (N:ℝ) := by
    change 4*B/(G₀*L^2*(T/2)) ≤ Real.log (N:ℝ) at hN
    have HH := (div_le_iff₀ hD).mp hN
    nlinarith only [HH]
  have H' := mul_le_mul_of_nonneg_right ht.1 (show 0≤G₀*L^2*Real.log (N:ℝ) by positivity)
  calc
    _≤B := by
      dsimp [B]
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _)
    _≤_ := by nlinarith only [H,H']


end RieszChaos.ProofsB
