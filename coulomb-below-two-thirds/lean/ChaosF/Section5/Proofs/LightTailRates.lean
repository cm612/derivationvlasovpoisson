module
public import ChaosF.Section5.Proofs.LightFarMeshRates
public import ChaosF.Section5.Proofs.LightFarCatalogueRates

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- The bounded outer tail has a signed whole-row impulse below
tStar, with a strict exponent margin independent of β. -/
theorem light_tail_rates (D : ℝ) (hD : 0<D) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→D*(Real.sqrt (likelihoodScale N*charge N)+likelihoodScale N*charge N)≤aTh N := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (2*D) (1/20) 1 0 (by norm_num) one_pos)
  refine ⟨N₀,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have ha : 0<aTh N := (inv_pos.mpr hn).trans_le (light_far_scale_floor N h2).2
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg hn.le,Real.rpow_one]
  have h1 : Real.sqrt (likelihoodScale N*charge N)/aTh N≤(N:ℝ)^(-1/20:ℝ) := by
    unfold aTh tStar likelihoodScale scRho scTau scH powScale
    rw [hq,Real.sqrt_eq_rpow,←Real.rpow_add hn,←Real.rpow_mul hn.le]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h2' : likelihoodScale N*charge N/aTh N≤(N:ℝ)^(-1/20:ℝ) := by
    unfold aTh tStar likelihoodScale scRho scTau scH powScale
    rw [hq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have he := hN₀ N hN
  simp only [pow_zero,mul_one,←neg_div] at he
  apply (div_le_one ha).1
  rw [mul_div_assoc,add_div]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hD.le,mul_le_mul_of_nonneg_left h2' hD.le,he]

/-- Uniform Bernstein threshold for a normalized kernel of cap qh. -/
theorem light_tail_bernstein_scale (a q p h X : ℝ) (ha : 0<a) (hq : 0<q)
    (hp : 0<p) (hh : 0<h) (hX : 0<X) (hXq : X*q=1) :
    Real.sqrt 3*(Real.sqrt (2*(X*((2*(q*h))*(2*(q*h))))*((a+4)*p))+
      2/3*(2*(q*h))*((a+4)*p))≤
      h*(Real.sqrt 3*(Real.sqrt (8*(a+4))+4/3*(a+4)))*(Real.sqrt (p*q)+p*q) := by
  have he : 2*(X*((2*(q*h))*(2*(q*h))))*((a+4)*p)=h^2*(8*(a+4))*(p*q) := by
    calc
      _ = (X*q)*(h^2*(8*(a+4))*(p*q)) := by ring
      _ = _ := by rw [hXq,one_mul]
  rw [he,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq hh.le]
  have hnon := mul_nonneg (show 0≤Real.sqrt 3*h by positivity)
    (show 0≤Real.sqrt (8*(a+4))*(p*q)+(4/3*(a+4))*Real.sqrt (p*q) by positivity)
  nlinarith only [hnon]

end ChaosF.Proofs
