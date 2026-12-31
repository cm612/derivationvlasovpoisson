module

public import RieszChaos.ProofsB.Cut.MixJetShiftScale

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter Set

set_option maxHeartbeats 670000 in
theorem cut_mix_common_scale {K : Set ℝ} {sc : ℝ→MidScales}
    (h : ShellMidScaleData K sc) {d A ε C K₀ : ℝ}
    (hε : 0<ε) (hεd : ε≤h.delta/4) (hε1 : ε<1) (hC : 0≤C) (hK : 0≤K₀)
    (Hpow : ∀ N : ℕ,1≤N→∀ z∈K,∀ x : ℝ,(N:ℝ)^(-A)≤x→x≤1→x^(d-(sc z).d)≤(N:ℝ)^ε)
    (Hlower : ∀ᶠ N : ℕ in atTop,∀ z∈K,(N:ℝ)^(-A)≤(sc z).c N) :
    ∀ᶠ N : ℕ in atTop,∀ z∈K,
      let a := sc z
      let c := a.c N
      let L := a.L N
      let ν := a.nu N
      (1+C*(N:ℝ)^ε+K₀*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4 ∧
      C*(N:ℝ)^ε*L/(N:ℝ)≤1/4 ∧
      C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-(h.delta/2)) := by
  obtain ⟨M,hM,HM⟩ := cut_mix_shift_scale h hε (by linarith [h.delta_pos]) Hpow Hlower
  have h1 : 0<h.delta-2*ε := by linarith [h.delta_pos]
  have h2 : 0<h.delta/2-ε := by linarith [h.delta_pos]
  have HT := eventually_mul_rpow_neg_le h1 (K := (1+C+K₀*C)*M) (by positivity) (by norm_num : 0<(1:ℝ)/4)
  have HL := eventually_mul_rpow_neg_le (show 0<1-ε by linarith) hC (by norm_num : 0<(1:ℝ)/4)
  have HA := eventually_mul_rpow_neg_le h2 (mul_nonneg hC hM) (show 0<(1:ℝ) by norm_num)
  filter_upwards [HM,HT,HL,HA,shellMidScaleData_eventually_basic h,eventually_ge_atTop (1:ℕ)] with N hm ht hl ha hb hn z hz
  intro a c L ν
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hn0 : 0<(N:ℝ) := by linarith
  have hNp : 1≤(N:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  let Q := (c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν)
  have hQ : 0≤Q := by unfold Q; positivity
  have hQM : Q≤M*(N:ℝ)^(-(h.delta-ε)) := hm z hz
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ((1+C+K₀*C)*(N:ℝ)^ε)*Q := by
        apply mul_le_mul_of_nonneg_right _ hQ
        linarith
      _ ≤ ((1+C+K₀*C)*(N:ℝ)^ε)*(M*(N:ℝ)^(-(h.delta-ε))) :=
        mul_le_mul_of_nonneg_left hQM (by positivity)
      _ = ((1+C+K₀*C)*M)*(N:ℝ)^(-(h.delta-2*ε)) := by
        rw [show -(h.delta-2*ε)=ε+(-(h.delta-ε)) by ring,Real.rpow_add hn0]
        ring
      _ ≤ _ := by simpa using ht
  · calc
      _ ≤ C*(N:ℝ)^ε/(N:ℝ) := by
        simpa only [mul_one] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL1 (show 0≤C*(N:ℝ)^ε by positivity)) hn0.le
      _ = C*(N:ℝ)^(-(1-ε)) := by
        rw [show -(1-ε)=ε+(-1) by ring,Real.rpow_add hn0,Real.rpow_neg_one]
        ring
      _ ≤ _ := by simpa using hl
  · have hQ' : c^(-1+d)/((N:ℝ)*ν)≤Q := by
      unfold Q
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    calc
      _ = C*(c^(-1+d)/((N:ℝ)*ν)) := by ring
      _ ≤ C*Q := mul_le_mul_of_nonneg_left hQ' hC
      _ ≤ C*(M*(N:ℝ)^(-(h.delta-ε))) := mul_le_mul_of_nonneg_left hQM hC
      _ = ((C*M)*(N:ℝ)^(-(h.delta/2-ε)))*(N:ℝ)^(-(h.delta/2)) := by
        rw [show -(h.delta-ε)=(-(h.delta/2-ε))+(-(h.delta/2)) by ring,Real.rpow_add hn0]
        ring
      _ ≤ 1*(N:ℝ)^(-(h.delta/2)) := mul_le_mul_of_nonneg_right (by simpa using ha) (by positivity)
      _ = _ := one_mul _

end RieszChaos.ProofsB
