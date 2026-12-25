module
public import ChaosF.Section6.Proofs.CurrentSignedBernsteinScale
public import ChaosF.Section6.PredDefs
public import ChaosF.Section4.Proofs.TestedProb
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6
open scoped ENNReal

/-- A constant (rather than power of N) number of matching colours
costs only a fixed increment in the confidence parameter. -/
theorem current_colour_confidence (m : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ t : ℝ,1≤t ∧ ∀ N,2≤N→
      ((2*m*(m+1)+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-t*likelihoodScale N))≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  let k : ℕ := 2*m*(m+1)+1
  let t := a+2*(k:ℝ)+1
  have hk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by unfold k; omega)
  refine ⟨t,by unfold t; linarith,?_⟩
  intro N hN
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hE : 2*(k:ℝ)≤Real.exp ((t-a)*likelihoodScale N) := by
    have h := Real.add_one_le_exp ((t-a)*likelihoodScale N)
    have h' := mul_le_mul_of_nonneg_left hp (show 0≤t-a by unfold t; linarith)
    unfold t at h' ⊢
    linarith
  have he : Real.exp (-t*likelihoodScale N)*Real.exp ((t-a)*likelihoodScale N)=Real.exp (-a*likelihoodScale N) := by
    rw [←Real.exp_add]
    congr 1
    ring
  change (k:ℝ≥0∞)*_≤_
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity : 0≤(k:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_le_mul_of_nonneg_right hE (Real.exp_pos (-t*likelihoodScale N)).le,he]

/-- Incorporate the exact constants in the independent matching tail.
The log powers are absorbed by the checked strict Bernstein margin. -/
theorem current_protected_tail_scale (m₁ mC mU : ℕ) (K B C U A V M t : ℝ)
    (hK : 0<K) (hB : 0<B) (hC : 0<C) (hU : 0<U) (hA : 0<A) (hV : 0<V)
    (hM : 0<M) (ht : 1≤t) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ β,BetaRange β→
      let h := scH N
      let p := likelihoodScale N
      let r := curSigR N
      let Δ := h^2*charge N/r^2
      let b := K*(charge N/coreRadius β N)
      let D := B*(charge N/(coreRadius β N)^2)*(2*C*logScale N^mC*Δ)
      let W := A*logScale N*(U*logScale N^mU*((N:ℝ)*h^2*charge N/r))
      let H := 2*M*V*((N:ℝ)*h*scRho N*((scRho N/scRf N)^8+scRf N/scBf N)+p*jStar N)
      ((2*m₁*(m₁+1)+1:ℕ):ℝ)*(H+Real.sqrt (2*(D*W)*(t*p))+(4/3)*b*(t*p))≤
        (N:ℝ)^(-0.000060:ℝ)*(p*h) := by
  let k : ℝ := 1+K+2*B*C*A*U+2*M*V+((2*m₁*(m₁+1)+1:ℕ):ℝ)
  let j := mC+mU+1
  have hk : 1≤k := by unfold k; linarith [show 0≤2*B*C*A*U by positivity,show 0≤2*M*V by positivity,show 0≤((2*m₁*(m₁+1)+1:ℕ):ℝ) by positivity]
  obtain ⟨N₀,hscale⟩ := current_signed_bernstein_scale k t hk ht j
  refine ⟨N₀,?_⟩
  intro N hn hN β hβ h p r Δ b D W H
  have hL := RepulsiveChaos.StepRest.step_logScale_one_le hN
  change 1≤logScale N at hL
  have hL₀ : 0≤logScale N := zero_le_one.trans hL
  have hn₀ : 0≤(N:ℝ) := by positivity
  have hPow : ∀ x : ℝ,0≤(N:ℝ)^x := fun x=>Real.rpow_nonneg hn₀ x
  have hCore : 0≤coreRadius β N := hPow _
  have hM₀ : 0≤charge N/(coreRadius β N)^2 := div_nonneg (by unfold charge; positivity) (sq_nonneg _)
  have ht₀ : 0≤t := zero_le_one.trans ht
  have hq₀ : 0≤charge N := by unfold charge; positivity
  have hJ₀ : 0≤jStar N := div_nonneg (mul_nonneg hq₀ (hPow _)) (sq_nonneg _)
  have hΔ₀ : 0≤Δ := by unfold Δ h r curSigR scH powScale charge; positivity
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hb : 0≤b := by unfold b charge coreRadius; positivity
  have hD : 0≤D := by unfold D Δ h r curSigR scH powScale charge coreRadius; positivity
  have hW : 0≤W := by unfold W h r curSigR scH powScale charge; positivity
  have hH : 0≤H := by
    unfold H
    apply mul_nonneg (by positivity)
    apply add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn₀ (hPow _)) (hPow _)) (add_nonneg (pow_nonneg (div_nonneg (hPow _) (hPow _)) _) (div_nonneg (hPow _) (hPow _))))
    exact mul_nonneg hp hJ₀
  have hP : 1≤logScale N^j := one_le_pow₀ hL
  have hK' : K≤k*logScale N^j := by unfold k; nlinarith only [mul_le_mul_of_nonneg_left hP (show 0≤k by linarith),hK.le,hB.le,hC.le,hA.le,hU.le,hM.le,hV.le,mul_nonneg (show 0≤2*B*C*A by positivity) hU.le,mul_nonneg (show 0≤2*M by positivity) hV.le,show 0≤((2*m₁*(m₁+1)+1:ℕ):ℝ) by positivity]
  have hProd : 2*B*C*A*U*logScale N^j≤k*logScale N^j := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL₀ _)
    unfold k
    nlinarith only [hK.le,mul_nonneg (show 0≤2*M by positivity) hV.le,show 0≤((2*m₁*(m₁+1)+1:ℕ):ℝ) by positivity]
  have hMean : 2*M*V≤k*logScale N^j := by
    have hkM : 2*M*V≤k := by unfold k; nlinarith only [hK.le,mul_nonneg (show 0≤2*B*C*A by positivity) hU.le,show 0≤((2*m₁*(m₁+1)+1:ℕ):ℝ) by positivity]
    exact hkM.trans (le_mul_of_one_le_right (zero_le_one.trans hk) hP)
  have hColour : ((2*m₁*(m₁+1)+1:ℕ):ℝ)≤k*logScale N^j := by
    have hkM : ((2*m₁*(m₁+1)+1:ℕ):ℝ)≤k := by unfold k; nlinarith only [hK.le,mul_nonneg (show 0≤2*B*C*A by positivity) hU.le,mul_nonneg (show 0≤2*M by positivity) hV.le]
    exact hkM.trans (le_mul_of_one_le_right (zero_le_one.trans hk) hP)
  have hscale' := hscale N hn hN β hβ
  let L := logScale N^j
  let Q := (N:ℝ)*h^2*charge N/r
  let Z := (N:ℝ)*h*scRho N*((scRf N/powScale (-90000) N)+(scRho N/scRf N)^8)+p*jStar N
  have hQ : 0≤Q := by unfold Q h r curSigR scH powScale charge; positivity
  have hZ : 0≤Z := by
    unfold Z
    apply add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn₀ (hPow _)) (hPow _)) (add_nonneg (div_nonneg (hPow _) (hPow _)) (pow_nonneg (div_nonneg (hPow _) (hPow _)) _)))
    exact mul_nonneg hp hJ₀
  have hD' : D*W≤k*L*(charge N/(coreRadius β N)^2)*Δ*Q := by
    calc
      _ = (2*B*C*A*U*logScale N^j)*(charge N/(coreRadius β N)^2)*Δ*Q := by
        unfold D W j Q
        rw [pow_add,pow_add,pow_one]
        ring
      _ ≤ _ := by gcongr
  have hH' : H≤k*L*Z := by
    change 2*M*V*((N:ℝ)*h*scRho N*((scRho N/scRf N)^8+scRf N/scBf N)+p*jStar N)≤_
    have heq : scBf N=powScale (-90000) N := rfl
    rw [heq]
    have hEq : ((N:ℝ)*h*scRho N*((scRho N/scRf N)^8+scRf N/powScale (-90000) N)+p*jStar N)=Z := by unfold Z; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hMean hZ
  have hb' : b≤k*L*(charge N/coreRadius β N) := mul_le_mul_of_nonneg_right hK' (by unfold charge coreRadius; positivity)
  have hV' : Real.sqrt (2*(D*W)*(t*p))≤Real.sqrt (2*(k*L*(charge N/(coreRadius β N)^2)*Δ*Q)*(t*p)) := by
    apply Real.sqrt_le_sqrt
    gcongr
  have hsum : H+Real.sqrt (2*(D*W)*(t*p))+(4/3)*b*(t*p)≤
      k*L*Z+Real.sqrt (2*(k*L*(charge N/(coreRadius β N)^2)*Δ*Q)*(t*p))+(4/3)*(k*L*(charge N/coreRadius β N))*(t*p) := by
    gcongr
  have hBsum : 0≤k*L*Z+Real.sqrt (2*(k*L*(charge N/(coreRadius β N)^2)*Δ*Q)*(t*p))+(4/3)*(k*L*(charge N/coreRadius β N))*(t*p) := by
    have hL' : 0≤L := pow_nonneg hL₀ _
    have hk' : 0≤k := zero_le_one.trans hk
    have hQ' : 0≤charge N/coreRadius β N := by unfold charge; positivity
    positivity
  have hprod := (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤((2*m₁*(m₁+1)+1:ℕ):ℝ))).trans
    (mul_le_mul_of_nonneg_right hColour hBsum)
  exact hprod.trans (by
    change k*L*(k*L*Z+Real.sqrt (2*(k*L*(charge N/(coreRadius β N)^2)*Δ*Q)*(t*p))+(4/3)*(k*L*(charge N/coreRadius β N))*(t*p))≤_
    unfold L Z Q Δ r h p jStar
    convert hscale' using 1 <;> ring)
end ChaosF.Proofs
