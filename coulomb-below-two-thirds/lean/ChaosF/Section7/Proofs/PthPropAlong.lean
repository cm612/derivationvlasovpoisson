module

public import ChaosF.Section7.Proofs.PthPropApply

/-! # Uniform order of choices for propagation -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_prop_along (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ)
    (ho : AlongPath P Bs T pad Cf cf χ (pth_together (pth_prop_endpoint χ) (pth_prop_middle χ))) :
    AlongPath P Bs T pad Cf cf χ pth_need_propagation := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨C,hC,m,NC,hC'⟩ := pth_refined_strong P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,hk⟩ := ho c₀ Cl ml m₁ hc₀
  refine ⟨max K₀ 1,c₂,hc₂,?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀,Ct₀,mt₀,ht⟩ := hk K ((le_max_left _ _).trans hK) c' hc'
  refine ⟨κ₀,max Ct₀ C,max mt₀ m,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨A,a,hA,ha,r,Nr,hA'⟩ := ht κ hκ Ct ((le_max_left _ _).trans hCt)
    mt ((le_max_left _ _).trans hmt) c₁ C₁ m₂ hc₁
  let D := max 1 C₁
  let e := min (1/100 : ℝ) (min c₁ a)
  have he : 0 < e := lt_min (by norm_num) (lt_min hc₁ ha)
  obtain ⟨Ne,habs⟩ := pth_inner_absorb (26*C*D) (m+m₂) he
  obtain ⟨Nd,hsmall⟩ := cap_small_power (e/2) (1/2) (half_pos he) (by norm_num)
  refine ⟨2*A,e/2,by positivity,half_pos he,r,NC+Nr+Ne+Nd,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := st_logScale_one hn
  have hl₀ := zero_le_one.trans hl
  have hp : F.P.Ok := by rw [(hF false).prof]; exact hP
  have ht' : L.I.InTime F.E.T :=
    ⟨(hF false).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF false).ok.stop),h.ok.len⟩
  have hh := (sub_nonneg.mpr ht'.order).trans ht'.length
  have ho' := hA' F N L Z U S₀ S (by omega) hF h
  have href := hC' F N L Z U S₀ S κ c₁ (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂)
    hc₁ (by omega) hF h
  have hc : C * logScale N ^ m ≤ Ct * logScale N ^ mt :=
    mul_le_mul ((le_max_right _ _).trans hCt)
      (pow_le_pow_right₀ hl ((le_max_right _ _).trans hmt)) (by positivity)
      (hC.le.trans ((le_max_right _ _).trans hCt))
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 1 ≤ D * logScale N ^ m₂ := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hl)
  have h2 : 2 ≤ (N:ℝ) ^ (e/2) := by
    have hx := hsmall N (by omega)
    rw [Real.rpow_neg hn₀.le, inv_le_comm₀ (by positivity) (by norm_num)] at hx
    simpa using hx
  rw [mul_assoc]
  refine pth_prop_apply hn ht' hp ((le_max_right _ _).trans hK) (by positivity) hc hd
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (by positivity)) h ho' h2 ?_ ?_ href
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · have hx := habs N (by omega) hn L hh (e/2) le_rfl
    rw [pow_add] at hx
    convert hx using 1
    unfold e
    ring

end ChaosF.Proofs
