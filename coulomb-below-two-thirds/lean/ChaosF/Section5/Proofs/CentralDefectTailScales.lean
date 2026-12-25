module
public import ChaosF.Section5.Proofs.CentralDefectScales
public import ChaosF.Section5.Proofs.CanonRowScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

/-- Uniform central signed tail exponents. The logarithmic budgets
are fixed before enlarging N, and the exponent has a strict saving
over p. -/
theorem central_defect_tail_scales (B C₀ : ℝ) (k : ℕ) (hB : 0<B) (hC₀ : 1≤C₀) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ (Bs : ℕ→ℝ) (Q : Piece),Q.Ok N Bs→Q.Central N→
      let K := C₀*logScale N^k
      let U := B*Q.U N
      let J := K*(1+Q.m N)
      let G := K*(Q.m N+Q.m N^2)
      let D₂ := K^2*(scH N/Q.ell^2+likelihoodScale N)
      let lam := (N:ℝ)^(eta/400)/scH N
      let L := (N:ℝ)^(-(eta/800))*(likelihoodScale N*scH N)
      lam*(U*K*J)≤1 ∧
      2*lam^2*(U^2*G*D₂)-lam*L≤-((N:ℝ)^(100315*eta+eta/1600)) := by
  let ε := eta/100
  have hε : 0<ε := by norm_num [ε,eta]
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (2*B*C₀^2) (3*ε/4) 1 (2*k) (by positivity) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (24*B^2*C₀^3) (ε/2) 1 (3*k) (by positivity) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 2 (ε/16) 1 0 (by positivity) one_pos)
  refine ⟨N₁+N₂+N₃,?_⟩
  intro N hN h2 Bs Q hQ hc K U J G D₂ lam L
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog : 1≤logScale N := mid_logScale_one_le N h2
  have hC₀0 : 0≤C₀ := zero_le_one.trans hC₀
  have hK : 0≤K := by unfold K; positivity
  have hU : 0≤U := by
    have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
    unfold U Piece.U charge; positivity
  have hlam : 0≤lam := by unfold lam; positivity
  have hscale := (central_edge_scales h2 hQ hc).1
  have hcap : lam*(U*K*J)≤2*B*K^2*(N:ℝ)^(-(3*ε/4)) := by
    have h := mul_le_mul_of_nonneg_left hscale (show 0≤lam*B*K^2 by positivity)
    have he : lam*scH N*(N:ℝ)^(-(eta/100))=(N:ℝ)^(-(3*ε/4)) := by
      unfold lam ε
      rw [div_mul_cancel₀ _ hh.ne',←Real.rpow_add hn]
      congr 1; ring
    change _≤_
    unfold U J
    calc
      _ = lam*B*K^2*(Q.U N*(1+Q.m N)) := by ring
      _ ≤ lam*B*K^2*(2*scH N*(N:ℝ)^(-(eta/100))) := h
      _ = _ := by rw [←he]; ring
  have hcap' : 2*B*K^2*(N:ℝ)^(-(3*ε/4))≤1 := by
    have h := hN₁ N (by omega)
    convert h using 1
    unfold K logScale RepulsiveChaos.logScale
    rw [pow_mul]; ring
  refine ⟨hcap.trans hcap',?_⟩
  have hvar := central_defect_variance_scale h2 hQ hc
  have hvar' : U^2*G*D₂≤12*B^2*K^3*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-ε) := by
    unfold U G D₂
    calc
      _ = B^2*K^3*((Q.U N)^2*(Q.m N+Q.m N^2)*(scH N/Q.ell^2+likelihoodScale N)) := by ring
      _ ≤ B^2*K^3*(12*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = _ := by unfold ε; ring
  have hlameq : lam^2*(scH N)^2*(N:ℝ)^(-ε)=(N:ℝ)^(-(ε/2)) := by
    unfold lam ε
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hh.ne'),←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    norm_num
    ring
  have hcost : 2*lam^2*(U^2*G*D₂)≤24*B^2*K^3*(N:ℝ)^(-(ε/2))*likelihoodScale N := by
    calc
      _ ≤ 2*lam^2*(12*B^2*K^3*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-ε)) :=
        mul_le_mul_of_nonneg_left hvar' (by positivity)
      _ = _ := by rw [←hlameq]; ring
  have hcost' : 24*B^2*K^3*(N:ℝ)^(-(ε/2))≤1 := by
    have h := hN₂ N (by omega)
    convert h using 1
    unfold K logScale RepulsiveChaos.logScale
    rw [pow_mul]; ring
  have hcost'' := hcost.trans ((mul_le_mul_of_nonneg_right hcost' hp.le).trans_eq (by ring))
  have hL : lam*L=likelihoodScale N*(N:ℝ)^(ε/8) := by
    unfold lam L ε
    rw [show (N:ℝ)^(eta/400)/scH N*((N:ℝ)^(-(eta/800))*(likelihoodScale N*scH N))=
      likelihoodScale N*((N:ℝ)^(eta/400)*(N:ℝ)^(-(eta/800))) by field_simp]
    rw [←Real.rpow_add hn]; congr 1; ring
  have hX : 2≤(N:ℝ)^(ε/16) := by
    have h := hN₃ N (by omega)
    simp only [pow_zero,mul_one] at h
    rw [Real.rpow_neg hn.le] at h
    rw [←div_eq_mul_inv] at h
    exact (div_le_one (Real.rpow_pos_of_pos hn _)).mp h
  have hX2 : (N:ℝ)^(ε/8)=((N:ℝ)^(ε/16))^2 := by rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]; congr 1; ring
  have he : (N:ℝ)^(100315*eta+eta/1600)=likelihoodScale N*(N:ℝ)^(ε/16) := by
    unfold likelihoodScale ε; rw [←Real.rpow_add hn]; congr 1; ring
  rw [hL,hX2,he]
  have hpow : 1+(N:ℝ)^(ε/16)≤((N:ℝ)^(ε/16))^2 := by nlinarith [mul_nonneg (show 0≤(N:ℝ)^(ε/16)-2 by linarith) (show 0≤(N:ℝ)^(ε/16) by positivity)]
  have hm := mul_le_mul_of_nonneg_left hpow hp.le
  linarith only [hcost'',hm]

end ChaosF.Proofs
