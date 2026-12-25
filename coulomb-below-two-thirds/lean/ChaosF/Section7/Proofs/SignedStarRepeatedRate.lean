module
public import ChaosF.Section7.Proofs.SignedStarMixedMoments
public import ChaosF.Section7.Proofs.SignedRepeatSquareRates

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Both choices of the mixed edge in a four-mark star pay the same
product of three edge scales. -/
theorem signed_star_repeated_rate (D q τ R : ℝ)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (J H V U : ℝ≥0∞)
    (hJ : J ≤ ENNReal.ofReal (D*τ*R^2)) (hH : H ≤ ENNReal.ofReal (D*q*τ^2))
    (hV : V ≤ ENNReal.ofReal (D*q*R^2)) (hU : U ≤ ENNReal.ofReal (D*q^2*τ)) :
    max (H*H*V) (J*H*U) ≤ ENNReal.ofReal (D^3*q^3*R^2*τ^4) := by
  apply max_le
  · refine (mul_le_mul' (mul_le_mul' hH hH) hV).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · refine (mul_le_mul' (mul_le_mul' hJ hH) hU).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- Scaling the four-mark mixed moment by the particle count, the
physical prefactor, and the projection cap leaves the quadratic budget. -/
theorem signed_star_repeated_square_scale {N : ℕ} (L : Restart N) (hOuter : L.Outer) (hN : 2 ≤ N)
    (D : ℝ) (hD : 0 ≤ D) :
    let q := charge N
    let τ := scTau N
    let R := scRf N
    T0 L*((q/R^2)*((N:ℝ)^4*(D^3*q^3*R^2*τ^4))) ≤
      D^3*((N:ℝ)*τ^3*gg N)*L.sq^2 := by
  dsimp only
  let q := charge N
  let τ := scTau N
  let R := scRf N
  have hq : 0 < q := by unfold q charge; positivity
  have hN₁ : 1 ≤ N := by omega
  obtain ⟨hR,_,hτ,hτ₁,_,_,hNq,_,_,_,_,_,_⟩ := coarse_scale_bounds N hN
  have hγ : 0 ≤ scGam N := by unfold scGam powScale; positivity
  have hg : 0 < gg N := by unfold gg charge scTau scRf powScale; positivity
  have hs : 0 < L.sq := by
    have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
    exact Real.sqrt_pos.2 (mul_pos hq hh)
  have hA := (signed_impulse_rate_margins L hOuter hN₁).2.2.2.2
  have hx : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hdec := Real.rpow_le_one_of_one_le_of_nonpos hx (show (-0.01:ℝ)≤0 by norm_num)
  have hr : scGam N*q ≤ τ*gg N*L.sq := ((div_le_iff₀ (by positivity : 0 < τ*gg N*L.sq)).mp
    (hA.trans hdec)).trans_eq (one_mul _)
  change T0 L*((q/R^2)*((N:ℝ)^4*(D^3*q^3*R^2*τ^4))) ≤ _
  calc
    _ = D^3*((N:ℝ)*τ^4)*L.sq*(scGam N*q)*((N:ℝ)*q)^3 := by
      unfold T0
      field_simp [show R ≠ 0 from hR.ne']
      <;> ring
    _ = D^3*((N:ℝ)*τ^4)*L.sq*(scGam N*q) := by rw [show (N:ℝ)*q=1 from hNq,one_pow,mul_one]
    _ ≤ D^3*((N:ℝ)*τ^4)*L.sq*(τ*gg N*L.sq) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (D^3*((N:ℝ)*τ^3*gg N)*L.sq^2)*τ^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hτ.le hτ₁)

end ChaosF.S7
