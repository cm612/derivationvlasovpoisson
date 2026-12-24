module
public import ChaosF.Section5.Proofs.CanonRowScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter CoulombCutoff RepulsiveChaos

/-- The full-to-list error, including the potentially larger omission
budget p₊² q/ρ for internal removed pairs, still fits strictly inside the
pτ scale. On retained sublists the signed row error is at the ph scale. -/
theorem canon_list_scales (C A : ℝ) (m : ℕ) (hC : 0<C) (hA : 0<A) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      let p := likelihoodScale N
      let h := scH N
      let τ := scTau N
      let ε := (N:ℝ)^(-1000*eta)*(h/muPlus h N)
      let L := A*logScale N^m*pPlus h N
      let M := C*charge N/scRho N
      (N:ℝ)^(-eta)*(p*τ)+3*L*ε+2*L^2*M≤(N:ℝ)^(-eta/2)*(p*τ) ∧
      L*(2*ε)≤(N:ℝ)^(-eta/2)*(p*h) := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 3 (eta/2) 1 0
    (by norm_num [eta]) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (9*A) (999.5*eta) 1 m
    (by norm_num [eta]) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (24*A^2*C) (195867.5*eta) 1 (2*m)
    (by norm_num [eta]) one_pos)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN h2
  let p := likelihoodScale N
  let h := scH N
  let τ := scTau N
  let ϵ := (N:ℝ)^(-1000*eta)*(h/muPlus h N)
  let L := A*logScale N^m*pPlus h N
  let M := C*charge N/scRho N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hhτ : h≤τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [h,τ,scH,scTau,powScale,eta])
  have hlog : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
  have hμ : 0<muPlus h N := by
    unfold muPlus h
    rw [canon_hc_exact N h2]
    positivity
  have hM : 0≤M := by unfold M charge scRho powScale; positivity
  have hL : 0≤L := by unfold L pPlus; exact mul_nonneg (mul_nonneg hA.le (pow_nonneg hlog _)) (mul_nonneg hp.le hμ.le)
  have he0 : 0≤ϵ := by positivity
  have hD : 3*L*ϵ=3*A*logScale N^m*(N:ℝ)^(-1000*eta)*(p*h) := by
    unfold L ϵ pPlus p
    field_simp
  have hbound1 : 3*(N:ℝ)^(-eta)*(p*τ)≤(N:ℝ)^(-eta/2)*(p*τ) := by
    have hs := hN₁ N (by omega)
    simp only [pow_zero,mul_one] at hs
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-eta/2)*(p*τ) by positivity)
    have he : (N:ℝ)^(-(eta/2))*(N:ℝ)^(-eta/2)=(N:ℝ)^(-eta) := by rw [← Real.rpow_add hn]; congr 1; ring
    change 3*(N:ℝ)^(-(eta/2))*((N:ℝ)^(-eta/2)*(p*τ))≤_ at hs'
    simp only [one_mul] at hs'
    convert hs' using 1
    rw [← he]
    ring
  have hbound2 : 9*L*ϵ≤(N:ℝ)^(-eta/2)*(p*h) := by
    have hs := hN₂ N (by omega)
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-eta/2)*(p*h) by positivity)
    change 9*A*logScale N^m*(N:ℝ)^(-(999.5*eta))*((N:ℝ)^(-eta/2)*(p*h))≤_ at hs'
    have he : (N:ℝ)^(-(999.5*eta))*(N:ℝ)^(-eta/2)=(N:ℝ)^(-1000*eta) := by rw [← Real.rpow_add hn]; congr 1; ring
    have hs'' : 9*A*logScale N^m*(N:ℝ)^(-1000*eta)*(p*h)≤(N:ℝ)^(-eta/2)*(p*h) := by
      simp only [one_mul] at hs'
      convert hs' using 1
      rw [← he]
      ring
    nlinarith only [hs'',hD]
  have hbound3 : 6*L^2*M≤(N:ℝ)^(-eta/2)*(p*τ) := by
    obtain ⟨_,hpp,_,_,_⟩ := canon_row_scales N h2
    have hqρ : charge N/scRho N=(N:ℝ)^(-434249*eta) := by
      rw [charge,scRho,powScale,← Real.rpow_neg_one,← Real.rpow_sub hn]
      congr 1
      norm_num [eta]
    have hLcap : L≤A*logScale N^m*(2*(N:ℝ)^(119251*eta)) := by
      unfold L
      exact mul_le_mul_of_nonneg_left hpp (by positivity)
    have he : 6*(A*logScale N^m*(2*(N:ℝ)^(119251*eta)))^2*M =
        24*A^2*C*logScale N^(2*m)*(N:ℝ)^(-195747*eta) := by
      unfold M
      rw [mul_div_assoc,hqρ]
      have hpow2 : ((N:ℝ)^(119251*eta))^2=(N:ℝ)^(238502*eta) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
        congr 1
        norm_num [eta]
      rw [mul_pow,mul_pow,mul_pow,← pow_mul,hpow2,Nat.mul_comm m 2]
      calc
        _ = 24*A^2*C*logScale N^(2*m)*((N:ℝ)^(238502*eta)*(N:ℝ)^(-434249*eta)) := by ring
        _ = _ := by rw [← Real.rpow_add hn,show 238502*eta+(-434249*eta)= -195747*eta by ring]
    have hb : 6*L^2*M≤6*(A*logScale N^m*(2*(N:ℝ)^(119251*eta)))^2*M := by
      gcongr
    refine (hb.trans_eq he).trans ?_
    have hs := hN₃ N (by omega)
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-eta/2)*(p*τ) by positivity)
    have hpow : (N:ℝ)^(-eta/2)*(p*τ)=(N:ℝ)^(120.5*eta) := by
      unfold p τ
      rw [p_mul_tau (by omega),powScale,← Real.rpow_add hn]
      congr 1
      norm_num [eta]
    rw [hpow] at hs' ⊢
    rw [mul_assoc,← Real.rpow_add hn,show -(195867.5*eta)+120.5*eta= -195747*eta by ring,one_mul] at hs'
    exact hs'
  have hbound2' : 9*L*ϵ≤(N:ℝ)^(-eta/2)*(p*τ) := hbound2.trans (by gcongr)
  exact ⟨by nlinarith only [hbound1,hbound2',hbound3],by nlinarith only [hbound2,mul_nonneg hL he0]⟩

end ChaosF.Proofs
