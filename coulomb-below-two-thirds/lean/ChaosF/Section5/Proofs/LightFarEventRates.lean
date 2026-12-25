module
public import ChaosF.Section5.Proofs.LightFarRates
public import ChaosF.Section5.Proofs.LightFarParameters

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- Both requirements of the separated-tuple event hold uniformly
for every central shell and every threshold above aTh. -/
theorem light_far_event_rates (a C : ℝ) (ha : 0<a) (hC : 0<C) :
    ∃ N₀ : ℕ, ∀ N≥N₀,2≤N→∀ y B : ℝ,scH N≤y→y≤1→aTh N≤B→
      let lam := min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)/(1000*C)
      6*(N:ℝ)^56≤Real.exp (lam/2) ∧
      2*(a+2)*likelihoodScale N/lam*y^3≤1 := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (120000*C) (50*eta) 1 1 (by norm_num [eta]) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (4000*C*(a+2)) (1/10) 1 0 (by norm_num) one_pos)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN h2 y B hy hy1 hB lam
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNR2 : (2:ℝ)≤N := by exact_mod_cast h2
  have hL := mid_logScale_one_le N h2
  obtain ⟨hh,_,_,_,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have hy0 := hh.trans_le hy
  have hB0 := (div_pos (coef_large_scales N h2).1 hh).trans_le hB
  let r := min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)
  obtain ⟨hr,hvol⟩ := light_far_rates N h2 y B hy hy1 hB
  have hr0 : 0<r := lt_min (by positivity) (by positivity)
  have he := hN₁ N (by omega)
  simp only [pow_one] at he
  change (120000*C)*logScale N*(N:ℝ)^(-(50*eta))≤1 at he
  rw [Real.rpow_neg hNR.le,←div_eq_mul_inv] at he
  have hrl : 120000*C*logScale N≤r :=
    ((div_le_one (Real.rpow_pos_of_pos hNR _)).mp he).trans hr
  have hlam : 60*logScale N≤lam/2 := by
    unfold lam
    have ht : 120*logScale N ≤ r/(1000*C) := (le_div_iff₀ (by positivity)).2 (by nlinarith only [hrl])
    change 60*logScale N≤(r/(1000*C))/2
    linarith
  have hgrid : 6*(N:ℝ)^56≤Real.exp (60*logScale N) := by
    have heL : Real.exp (logScale N)=2*(N:ℝ) := by unfold logScale RepulsiveChaos.logScale; rw [Real.exp_log (by positivity)]
    rw [show (60:ℝ)=((60:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,heL,mul_pow]
    have hn56 : (N:ℝ)^56≤(N:ℝ)^60 := pow_le_pow_right₀ (by linarith) (by omega)
    have hn60 : 0≤(N:ℝ)^60 := by positivity
    exact (mul_le_mul_of_nonneg_left hn56 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hn60)
  refine ⟨hgrid.trans (Real.exp_le_exp.mpr hlam),?_⟩
  have hrec := light_far_reciprocal (N:ℝ) y B hNR hy0 hB0
  have hvol' : likelihoodScale N*(1/r)*y^3≤2*(N:ℝ)^(-1/10:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec hp.le) (by positivity)).trans hvol
  have hsmall := hN₂ N (by omega)
  simp only [pow_zero,mul_one] at hsmall
  rw [←neg_div] at hsmall
  change 4000*C*(a+2)*(N:ℝ)^(-1/10:ℝ)≤1 at hsmall
  calc
    _ = 2000*C*(a+2)*(likelihoodScale N*(1/r)*y^3) := by
      unfold lam
      change 2*(a+2)*likelihoodScale N/(r/(1000*C))*y^3=_
      field_simp [hr0.ne',hC.ne'] <;> ring
    _ ≤ 2000*C*(a+2)*(2*(N:ℝ)^(-1/10:ℝ)) :=
      mul_le_mul_of_nonneg_left hvol' (by positivity)
    _ ≤ _ := by nlinarith only [hsmall]

end ChaosF.Proofs
