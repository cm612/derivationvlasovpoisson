module
public import ChaosF.Section5.Proofs.MidLinearProbScale
public import ChaosF.Section5.Proofs.CanonListAbsorb

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

theorem mid_linear_tail_scales (C Cg : ℝ) (k : ℕ) (hC : 1≤C) (hCg : 0≤Cg) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ (Bs : ℕ→ℝ) (Q : Piece),Q.Ok N Bs→
      let K := C*logScale N^k
      let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
      let J := K*(1+Q.m N)
      let B := K*b
      let Γ := K*(charge N/scRho N^2*scTau N^3+scTau N^4)
      let D₂ := K*scH N
      let v := scH N*(N:ℝ)^(-10000*eta)
      let lam := (N:ℝ)^(2000*eta)/scH N
      let L := (likelihoodScale N*scH N)*(N:ℝ)^(-1000*eta)
      Cg*(Q.U N/Q.ell)*J*B≤v ∧ lam*v≤1 ∧
      2*lam^2*(Γ*D₂)-lam*L≤-((N:ℝ)^(100315*eta+500*eta)) ∧
      -L/v≤-((N:ℝ)^(100315*eta+500*eta)) := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (20*Cg*C^2) (20000*eta) 1 (2*k) (by norm_num [eta]) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4*C^2) (4000*eta) 1 (2*k) (by norm_num [eta]) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 2 (500*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨N₁+N₂+N₃,?_⟩
  intro N hNN hN Bs Q hQ K b J B Γ D₂ v lam L
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog : 1≤logScale N := mid_logScale_one_le N hN
  have hK : 0≤K := by unfold K; positivity [zero_le_one.trans hC]
  have hv : 0<v := by unfold v; positivity
  have hlam : 0≤lam := by unfold lam; positivity
  have hcap := mid_linear_cap_scale hN hQ
  have hcap' : Cg*(Q.U N/Q.ell)*J*B≤20*Cg*K^2*(N:ℝ)^(-20000*eta)*v := by
    calc
      _ = Cg*K^2*(Q.U N/Q.ell*(1+Q.m N)*b) := by unfold J B; ring
      _ ≤ Cg*K^2*(20*scH N*(N:ℝ)^(-30000*eta)) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = _ := by unfold v; rw [show -30000*eta=-20000*eta+ -10000*eta by ring,Real.rpow_add hn]; ring
  have hA : 20*Cg*K^2*(N:ℝ)^(-20000*eta)≤1 := by
    have h := hN₁ N (by omega)
    unfold K
    rw [mul_pow,←pow_mul,show k*2=2*k by omega]
    simpa only [mul_assoc,neg_mul,logScale] using h
  have hcap'' : Cg*(Q.U N/Q.ell)*J*B≤v := hcap'.trans (mul_le_of_le_one_left hv.le hA)
  have hlamv : lam*v≤1 := by
    have he : lam*v=(N:ℝ)^(-8000*eta) := by unfold lam v; field_simp; rw [←Real.rpow_add hn]; congr 1; ring
    rw [he]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hvar : Γ*D₂≤2*K^2*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-8000*eta) := by
    unfold Γ D₂
    have h := mul_le_mul_of_nonneg_left (mid_linear_variance_scale N hN) (sq_nonneg K)
    nlinarith only [h]
  have hlameq : lam^2*(scH N)^2*(N:ℝ)^(-8000*eta)=(N:ℝ)^(-4000*eta) := by
    unfold lam
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hh.ne'),←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1; ring
  have hvar' : 2*lam^2*(Γ*D₂)≤4*K^2*(N:ℝ)^(-4000*eta)*likelihoodScale N := by
    calc
      _ ≤ 2*lam^2*(2*K^2*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-8000*eta)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = _ := by rw [←hlameq]; ring
  have hA' : 4*K^2*(N:ℝ)^(-4000*eta)≤1 := by
    have h := hN₂ N (by omega)
    unfold K
    rw [mul_pow,←pow_mul,show k*2=2*k by omega]
    simpa only [mul_assoc,neg_mul,logScale] using h
  have hvar'' : 2*lam^2*(Γ*D₂)≤likelihoodScale N := hvar'.trans (mul_le_of_le_one_left hp.le hA')
  have hL : lam*L=likelihoodScale N*(N:ℝ)^(1000*eta) := by
    unfold lam L
    rw [show (N:ℝ)^(2000*eta)/scH N*(likelihoodScale N*scH N*(N:ℝ)^(-1000*eta))=
      likelihoodScale N*((N:ℝ)^(2000*eta)*(N:ℝ)^(-1000*eta)) by field_simp]
    rw [←Real.rpow_add hn]; congr 1; ring
  have hx : 2≤(N:ℝ)^(500*eta) := by
    have h := hN₃ N (by omega)
    simp only [pow_zero,mul_one,←Real.rpow_neg hn.le] at h
    have hp' : 0<(N:ℝ)^(500*eta) := Real.rpow_pos_of_pos hn _
    rw [Real.rpow_neg hn.le] at h
    exact (div_le_one hp').mp (by simpa only [div_eq_mul_inv,neg_mul] using h)
  have hX : (N:ℝ)^(1000*eta)=(N:ℝ)^(500*eta)*(N:ℝ)^(500*eta) := by rw [←Real.rpow_add hn]; congr 1; ring
  have hP : likelihoodScale N≤(N:ℝ)^(100315*eta+500*eta) := by
    unfold likelihoodScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hP' : 2*(N:ℝ)^(100315*eta+500*eta)≤likelihoodScale N*(N:ℝ)^(1000*eta) := by
    unfold likelihoodScale
    rw [Real.rpow_add hn  _ (500*eta),hX]
    have h := mul_le_mul_of_nonneg_left hx (show 0≤(N:ℝ)^(100315*eta)*(N:ℝ)^(500*eta) by positivity)
    nlinarith only [h]
  refine ⟨hcap'',hlamv,?_,?_⟩
  · rw [hL]; linarith only [hvar'',hP,hP']
  · have he : L/v=(N:ℝ)^(100315*eta+9000*eta) := by
      unfold L v likelihoodScale
      rw [show (N:ℝ)^(100315*eta)*scH N*(N:ℝ)^(-1000*eta)/(scH N*(N:ℝ)^(-10000*eta))=
        (N:ℝ)^(100315*eta)*((N:ℝ)^(-1000*eta)/(N:ℝ)^(-10000*eta)) by field_simp]
      rw [←Real.rpow_sub hn,←Real.rpow_add hn]; congr 1; ring
    rw [neg_div,he]
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]))

end ChaosF.Proofs
