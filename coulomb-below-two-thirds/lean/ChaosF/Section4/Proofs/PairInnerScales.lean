module
public import ChaosF.Section4.Proofs.PairReference

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open scoped Topology

private theorem pair_small_power (a d : ℝ) (ha : 0<a) (hd : 0<d) :
    ∃ N₀ : ℕ,∀ N≥N₀,(N:ℝ)^(-a)≤d := by
  have ht := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact eventually_atTop.mp (ht.eventually (eventually_le_nhds hd))

/-- Uniform inner-step smallness, cutoff versus visit scale and
the strict fast-pair threshold. No constants depend on β. -/
theorem pair_inner_scales (Cf : ℝ) (hCf : 0<Cf) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β, BetaRange β →
      let ε := coreRadius β N
      let h := scH N
      0<h ∧ h≤1 ∧ Cf*h≤1/16 ∧ Cf*h^2≤1/16 ∧
      0<ε ∧ 3*ε≤scTau N ∧ 32*ε^5<charge N^2*h^2*likelihoodScale N := by
  obtain ⟨N₁,hN₁⟩ := pair_small_power (260880*eta) (1/(16*Cf)) (by norm_num [eta]) (by positivity)
  obtain ⟨N₂,hN₂⟩ := pair_small_power (599806*eta) (1/3) (by norm_num [eta]) (by norm_num)
  refine ⟨max 64 (max N₁ N₂),?_⟩
  intro N hN h2 β hβ ε h
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hh1 : h≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hε : 0<ε := Real.rpow_pos_of_pos hn _
  have hε' : ε≤(N:ℝ)^(-7/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.1])
  have hs : Cf*h≤1/16 := by
    have hhbound : h≤1/(16*Cf) := by simpa only [h,scH,powScale,Int.cast_neg,Int.cast_ofNat,neg_mul] using hN₁ N (by omega)
    have he := (le_div_iff₀ (show 0<16*Cf by positivity)).1 hhbound
    linarith only [he]
  refine ⟨hh,hh1,hs,by nlinarith only [hs,mul_nonneg (mul_nonneg hCf.le hh.le) (sub_nonneg.mpr hh1)],hε,?_,?_⟩
  · have he : (N:ℝ)^(-7/10:ℝ)=(N:ℝ)^(-(599806*eta))*scTau N := by
      unfold scTau powScale
      rw [←Real.rpow_add hn]; congr 1; norm_num [eta]
    have he' := mul_le_mul_of_nonneg_right (hN₂ N (by omega)) (show 0≤scTau N by unfold scTau powScale; positivity)
    rw [←he] at he'
    linarith
  · have hN64 : (64:ℝ)≤N := by exact_mod_cast (show 64≤N by omega)
    have hpow := pow_le_pow_left₀ hε.le hε' 5
    have hh' : (N:ℝ)*((N:ℝ)^(-7/10:ℝ))^5≤charge N^2*h^2*likelihoodScale N := by
      unfold charge h scH powScale likelihoodScale
      have hq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
      rw [hq]
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    exact (mul_lt_mul_of_pos_right (show (32:ℝ)<N by linarith) (pow_pos hε 5)).trans_le
      ((mul_le_mul_of_nonneg_left hpow hn.le).trans hh')

/-- A near core visit cannot be in the r/h branch of the price.
This is precisely the individual price-square condition. -/
theorem pair_fast_core {N : ℕ} {r h u ε v : ℝ} (hr : 0<r) (hh : 0<h) (hε : 0<ε)
    (hp : 0<likelihoodScale N) (hq : 0<charge N)
    (hnear : r≤2*ε) (hu : u=max v (r/h))
    (hprice : (charge N/(r*u))^2/u≤h/likelihoodScale N)
    (hscale : 32*ε^5<charge N^2*h^2*likelihoodScale N) :
    u=v := by
  by_cases hslow : v≤r/h
  · have he : u=r/h := hu.trans (max_eq_right hslow)
    rw [he] at hprice
    have hp' : (charge N/(r*(r/h)))^2/(r/h)=(charge N^2*h^3)/r^5 := by field_simp <;> ring
    rw [hp'] at hprice
    have hcross := (div_le_div_iff₀ (pow_pos hr 5) hp).1 hprice
    have h' : charge N^2*h^2*likelihoodScale N≤r^5 := by
      apply (mul_le_mul_iff_right₀ hh).1
      convert hcross using 1 <;> ring
    have hr5 := pow_le_pow_left₀ hr.le hnear 5
    nlinarith only [h',hr5,hscale]
  · exact hu.trans (max_eq_left (le_of_not_ge hslow))

end ChaosF.Proofs
