module
public import ChaosF.Section5.Proofs.CanonListScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter CoulombCutoff RepulsiveChaos

/-- Absorption for arbitrary positive exponents returned by the two
previous nodes, rather than relying on the values of opaque witnesses. -/
theorem canon_list_absorb (C A cAvg cRow : ℝ) (m : ℕ)
    (hC : 0<C) (hA : 0<A) (hAvg : 0<cAvg) (hRow : 0<cRow) :
    ∃ c : ℝ,0<c ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      let p := likelihoodScale N
      let h := scH N
      let τ := scTau N
      let ε := (N:ℝ)^(-cRow)*(h/muPlus h N)
      let L := A*logScale N^m*pPlus h N
      let M := C*charge N/scRho N
      (N:ℝ)^(-cAvg)*(p*τ)+3*L*ε+2*L^2*M≤(N:ℝ)^(-c)*(p*τ) ∧
      L*(2*ε)≤(N:ℝ)^(-c)*(p*h) := by
  let d := min (min cAvg cRow) eta/4
  have hd : 0<d := div_pos (lt_min (lt_min hAvg hRow) (by norm_num [eta])) (by norm_num)
  have hdA : d<cAvg := by
    have hh := (min_le_left (min cAvg cRow) eta).trans (min_le_left cAvg cRow)
    dsimp [d]; linarith
  have hdR : d<cRow := by
    have hh := (min_le_left (min cAvg cRow) eta).trans (min_le_right cAvg cRow)
    dsimp [d]; linarith
  have hde : d<eta/2 := by
    have hh := min_le_right (min cAvg cRow) eta
    dsimp [d]; linarith [show 0<eta by norm_num [eta]]
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 3 (cAvg-d) 1 0 (sub_pos.mpr hdA) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (9*A) (cRow-d) 1 m (sub_pos.mpr hdR) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 3 (eta/2-d) 1 0 (sub_pos.mpr hde) one_pos)
  obtain ⟨N₄,hFixed⟩ := canon_list_scales C A m hC hA
  refine ⟨d,hd,max N₁ (max N₂ (max N₃ N₄)),?_⟩
  intro N hN h2
  let p := likelihoodScale N
  let h := scH N
  let τ := scTau N
  let ϵ := (N:ℝ)^(-cRow)*(h/muPlus h N)
  let L := A*logScale N^m*pPlus h N
  let M := C*charge N/scRho N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hhτ : h≤τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [h,τ,scH,scTau,powScale,eta])
  have hlog : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
  have hμ : 0<muPlus h N := by unfold muPlus h; rw [canon_hc_exact N h2]; positivity
  have hM : 0≤M := by unfold M charge scRho powScale; positivity
  have hL : 0≤L := by unfold L pPlus; exact mul_nonneg (mul_nonneg hA.le (pow_nonneg hlog _)) (mul_nonneg hp.le hμ.le)
  have he0 : 0≤ϵ := by positivity
  have hD : 3*L*ϵ=3*A*logScale N^m*(N:ℝ)^(-cRow)*(p*h) := by unfold L ϵ pPlus p; field_simp
  have hbound1 : 3*(N:ℝ)^(-cAvg)*(p*τ)≤(N:ℝ)^(-d)*(p*τ) := by
    have hs := hN₁ N (by omega)
    simp only [pow_zero,mul_one] at hs
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-d)*(p*τ) by positivity)
    have he : (N:ℝ)^(-(cAvg-d))*(N:ℝ)^(-d)=(N:ℝ)^(-cAvg) := by rw [← Real.rpow_add hn]; congr 1; ring
    simp only [one_mul] at hs'
    convert hs' using 1
    rw [← he]
    ring
  have hbound2 : 9*L*ϵ≤(N:ℝ)^(-d)*(p*h) := by
    have hs := hN₂ N (by omega)
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-d)*(p*h) by positivity)
    have he : (N:ℝ)^(-(cRow-d))*(N:ℝ)^(-d)=(N:ℝ)^(-cRow) := by rw [← Real.rpow_add hn]; congr 1; ring
    simp only [one_mul] at hs'
    have hh' : 9*A*logScale N^m*(N:ℝ)^(-cRow)*(p*h)≤(N:ℝ)^(-d)*(p*h) := by
      convert hs' using 1
      rw [← he]
      simp only [logScale]
      ring
    nlinarith only [hh',hD]
  have hbound3 : 6*L^2*M≤(N:ℝ)^(-d)*(p*τ) := by
    have hFix := (hFixed N (by omega) h2).1
    change (N:ℝ)^(-eta)*(p*τ)+3*L*((N:ℝ)^(-1000*eta)*(h/muPlus h N))+2*L^2*M≤_ at hFix
    have htiny : 2*L^2*M≤(N:ℝ)^(-eta/2)*(p*τ) := by
      nlinarith [mul_nonneg (show 0≤(N:ℝ)^(-eta) by positivity) (mul_nonneg hp.le hτ.le),
        mul_nonneg (show 0≤3*L by positivity) (show 0≤(N:ℝ)^(-1000*eta)*(h/muPlus h N) by positivity)]
    have hs := hN₃ N (by omega)
    simp only [pow_zero,mul_one] at hs
    have hs' := mul_le_mul_of_nonneg_right hs (show 0≤(N:ℝ)^(-d)*(p*τ) by positivity)
    have he : (N:ℝ)^(-(eta/2-d))*(N:ℝ)^(-d)=(N:ℝ)^(-eta/2) := by rw [← Real.rpow_add hn]; congr 1; ring
    simp only [one_mul] at hs'
    have h' : 3*(N:ℝ)^(-eta/2)*(p*τ)≤(N:ℝ)^(-d)*(p*τ) := by
      convert hs' using 1
      rw [← he]
      ring
    nlinarith only [htiny,h']
  have hbound2' : 9*L*ϵ≤(N:ℝ)^(-d)*(p*τ) := hbound2.trans (by gcongr)
  exact ⟨by nlinarith only [hbound1,hbound2',hbound3],by nlinarith only [hbound2,mul_nonneg hL he0]⟩

end ChaosF.Proofs
