module
public import ChaosF.Section7.Proofs.SignedTubeGrid
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The polynomial phase box and mesh used in the actual near
test have logarithmic grid entropy, with no datum-dependent constant. -/
theorem signed_actual_grid_entropy (Cf : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    let x : ℝ := N
    let δ := 1/(2*Real.exp (1+Cf)*x^2)
    let D := 4*Real.exp (1+Cf)+5
    let C := 18+Real.log (D^6+1)
    Real.log (((signedPhaseGrid δ x x).card:ℝ)+1) ≤ C*logScale N := by
  let x : ℝ := N
  let δ := 1/(2*Real.exp (1+Cf)*x^2)
  let D := 4*Real.exp (1+Cf)+5
  let C := 18+Real.log (D^6+1)
  have hx₂ : 2≤x := by change (2:ℝ)≤(N:ℝ); exact_mod_cast hN
  have hx : 1≤x := by linarith
  have hx₀ : 0<x := by linarith
  have hδ : 0<δ := by unfold δ; positivity
  have hD : 0<D := by unfold D; positivity
  have hC : 0≤Real.log (D^6+1) := Real.log_nonneg (by linarith [pow_nonneg hD.le (6:ℕ)])
  have hxδ : x/δ=2*Real.exp (1+Cf)*x^3 := by unfold δ; rw [div_div_eq_mul_div,div_one]; ring
  have hceil : (⌈x/δ⌉₊:ℝ)≤2*Real.exp (1+Cf)*x^3+1 := by
    rw [←hxδ]
    exact (Nat.ceil_lt_add_one (div_nonneg hx₀.le hδ.le)).le
  have hp : (1:ℝ)≤x^3 := one_le_pow₀ hx
  have hg₁ : (2:ℝ)*((⌈x/δ⌉₊:ℝ)+1)+1≤D*x^3 := by
    unfold D
    nlinarith
  have hgrid : ((signedPhaseGrid δ x x).card:ℝ) ≤ (D*x^3)^6 := by
    have h₀ := signed_phase_grid_size δ x x
    have h₁ : ((signedPhaseGrid δ x x).card:ℝ) ≤
        (2*((⌈x/δ⌉₊:ℝ)+1)+1)^3*(2*((⌈x/δ⌉₊:ℝ)+1)+1)^3 := by exact_mod_cast h₀
    have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*((⌈x/δ⌉₊:ℝ)+1)+1) hg₁ 3
    exact h₁.trans ((mul_le_mul h₂ h₂ (by positivity) (by positivity)).trans_eq (by ring))
  have hpower : (1:ℝ)≤x^18 := one_le_pow₀ hx
  have hgrid' : ((signedPhaseGrid δ x x).card:ℝ)+1≤(D^6+1)*x^18 := by
    calc
      _ ≤ (D*x^3)^6+1 := add_le_add hgrid le_rfl
      _ ≤ _ := by
        rw [show (D*x^3)^6 = D^6*x^18 by ring,add_mul,one_mul]
        exact add_le_add le_rfl hpower
  have hl : Real.log x≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    change Real.log x ≤ Real.log (2*x)
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hl₁ := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  change Real.log (((signedPhaseGrid δ x x).card:ℝ)+1) ≤ C*logScale N
  calc
    _ ≤ Real.log ((D^6+1)*x^18) := Real.log_le_log (by positivity) hgrid'
    _ = Real.log (D^6+1)+18*Real.log x := by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]; norm_num
    _ ≤ _ := by
      unfold C
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hl₁)]

end ChaosF.S7
