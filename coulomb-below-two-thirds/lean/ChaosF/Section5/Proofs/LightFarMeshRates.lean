module
public import ChaosF.Section5.Proofs.LightFarRates

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

theorem light_far_scale_floor (N : ℕ) (hN : 2≤N) :
    (N:ℝ)⁻¹≤scH N ∧ (N:ℝ)⁻¹≤aTh N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have he : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  rw [he]
  constructor
  · unfold scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold aTh tStar likelihoodScale scRho scTau scH powScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- Interpolation and the fast mean are negligible at the lowest
threshold, uniformly in the whole shell family. -/
theorem light_far_mesh_rates (Cf D K : ℝ) (hCf : 0<Cf) (hD : 0<D) (hK : 0≤K) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ y : ℝ,scH N≤y→y≤1→
      (1+logScale N^2+Cf)*lightMesh N≤y/4 ∧
      2*D*(1+logScale N^2+Cf)*lightMesh N/y^3≤aTh N ∧
      (N:ℝ)*(K*(N:ℝ)^(-10:ℝ))*(4*charge N/y^2)≤aTh N ∧
      logScale N^2+2*(logScale N^2+Cf+4)≤(N:ℝ)^2 := by
  let C := (4+2*D+4*K)*(2+Cf)
  have hC : 0<C := by unfold C; positivity
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C 6 1 2 (by norm_num) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (11+2*Cf) 2 1 2 (by norm_num) one_pos)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN h2 y hy hy1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hL := mid_logScale_one_le N h2
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  obtain ⟨hh,ha⟩ := light_far_scale_floor N h2
  have hy' : (N:ℝ)⁻¹≤y := hh.trans hy
  have hy0 : 0<y := (inv_pos.mpr hn).trans_le hy'
  have hmesh := light_mesh_eq N h2
  have hq : charge N=(N:ℝ)⁻¹ := rfl
  have hq0 : 0≤charge N := by rw [hq]; positivity
  have hN1' := hN₁ N (by omega)
  change C*logScale N^2*(N:ℝ)^(-(6:ℝ))≤1 at hN1'
  rw [Real.rpow_neg hn.le,←div_eq_mul_inv] at hN1'
  rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hN1'
  have hNL : C*logScale N^2≤(N:ℝ)^6 := (div_le_one (by positivity)).mp hN1'
  have hCoeff : 1+logScale N^2+Cf≤(2+Cf)*logScale N^2 := by
    nlinarith [mul_nonneg (show 0≤1+Cf by positivity) (sub_nonneg.mpr hL2)]
  have hNL1 : 4*(1+logScale N^2+Cf)≤(N:ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left hCoeff (by norm_num)).trans ?_
    exact (show 4*((2+Cf)*logScale N^2)≤C*logScale N^2 by unfold C; nlinarith [mul_nonneg (show 0≤2*D+4*K by positivity) (show 0≤(2+Cf)*logScale N^2 by positivity)]).trans hNL
  have hNL2 : 2*D*(1+logScale N^2+Cf)≤(N:ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left hCoeff (by positivity)).trans ?_
    exact (show 2*D*((2+Cf)*logScale N^2)≤C*logScale N^2 by unfold C; nlinarith [mul_nonneg (show 0≤4+4*K by positivity) (show 0≤(2+Cf)*logScale N^2 by positivity)]).trans hNL
  have hNK : 4*K≤(N:ℝ)^6 := by
    refine (show 4*K≤C*logScale N^2 by
      have he := mul_le_mul_of_nonneg_left hL2 hC.le
      unfold C at he ⊢
      nlinarith [mul_nonneg hK (show 0≤Cf by positivity),mul_nonneg hD.le hCf.le]).trans hNL
  have hN9 : (N:ℝ)^6≤(N:ℝ)^9 := pow_le_pow_right₀ hn1 (by omega)
  have hN7 : (N:ℝ)^6≤(N:ℝ)^7 := pow_le_pow_right₀ hn1 (by omega)
  have hNpow (j : ℕ) : 0<(N:ℝ)^j := by positivity
  have hmesh1 : lightMesh N=(N:ℝ)^(-10:ℝ) := rfl
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = (1+logScale N^2+Cf)/(N:ℝ)^10 := by rw [hmesh,div_eq_mul_inv]
      _ ≤ (N:ℝ)⁻¹/4 := by
        apply (div_le_iff₀ (hNpow 10)).2
        rw [show (N:ℝ)^10=(N:ℝ)*(N:ℝ)^9 by ring]
        field_simp [hn.ne']
        linarith [hNL1.trans hN9]
      _ ≤ _ := div_le_div_of_nonneg_right hy' (by norm_num)
  · calc
      _ ≤ 2*D*(1+logScale N^2+Cf)*lightMesh N/((N:ℝ)⁻¹)^3 :=
        div_le_div_of_nonneg_left (by positivity [light_mesh_pos N h2]) (by positivity) (pow_le_pow_left₀ (by positivity) hy' 3)
      _ = (2*D*(1+logScale N^2+Cf))/(N:ℝ)^7 := by rw [hmesh]; field_simp [hn.ne'] <;> ring
      _ ≤ (N:ℝ)⁻¹ := by
        apply (div_le_iff₀ (hNpow 7)).2
        rw [show (N:ℝ)^7=(N:ℝ)*(N:ℝ)^6 by ring]
        simpa [←mul_assoc,hn.ne'] using hNL2
      _ ≤ _ := ha
  · calc
      _ ≤ (N:ℝ)*(K*(N:ℝ)^(-10:ℝ))*(4*charge N/((N:ℝ)⁻¹)^2) := by
        gcongr
      _ = 4*K/(N:ℝ)^8 := by rw [←hmesh1,hmesh,hq]; field_simp [hn.ne'] <;> ring
      _ ≤ (N:ℝ)⁻¹ := by
        apply (div_le_iff₀ (hNpow 8)).2
        rw [show (N:ℝ)^8=(N:ℝ)*(N:ℝ)^7 by ring]
        simpa [←mul_assoc,hn.ne'] using hNK.trans hN7
      _ ≤ _ := ha
  · have hN2' := hN₂ N (by omega)
    change (11+2*Cf)*logScale N^2*(N:ℝ)^(-(2:ℝ))≤1 at hN2'
    rw [Real.rpow_neg hn.le,Real.rpow_two,←div_eq_mul_inv] at hN2'
    have he := (div_le_one (by positivity : 0<(N:ℝ)^2)).mp hN2'
    nlinarith [mul_nonneg (show 0≤8+2*Cf by positivity) (sub_nonneg.mpr hL2)]

end ChaosF.Proofs
