module

public import RieszChaos.ProofsB.Cut.MixJetShiftScale
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter RieszChaos.N2

set_option maxHeartbeats 690000 in
theorem cut_mix_complement_threshold {U : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData U sc) {d₀ A ε C K : ℝ}
    (hε : 0 < ε) (hεd : ε ≤ hsc.delta/8) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (Hpow : ∀ N : ℕ,1≤N→∀ z∈U,∀ x : ℝ,(N:ℝ)^(-A)≤x→x≤1→x^(d₀-(sc z).d)≤(N:ℝ)^ε)
    (Hlower : ∀ᶠ N : ℕ in atTop,∀ z∈U,(N:ℝ)^(-A)≤(sc z).c N) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ U,
      let c := (sc z).c N
      let L := (sc z).L N
      let ν := (sc z).nu N
      (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d₀)+L^3*c^(-2+d₀))/((N:ℝ)*ν))≤1/4 ∧
      C*(N:ℝ)^ε*L/(N:ℝ)≤1/4 ∧
      C*c^(-1+d₀)/((N:ℝ)*ν)≤(N:ℝ)^(-(hsc.delta/2)) := by
  have hδ := hsc.delta_pos
  obtain ⟨M,hM,HM⟩ := cut_mix_shift_scale hsc hε (by linarith) Hpow Hlower
  obtain ⟨E,hE,HE⟩ := hsc.h_little
  obtain ⟨B,hB,HB⟩ := hsc.L_little_h
  have H₁ := eventually_mul_rpow_neg_le (show 0 < hsc.delta-2*ε by linarith)
    (show 0 ≤ (1+C+K*C)*M by positivity) (by norm_num : (0:ℝ)<1/4)
  have H₂ := eventually_mul_rpow_neg_le (show 0 < hsc.delta-ε by linarith)
    (mul_nonneg hC hE) (by norm_num : (0:ℝ)<1/4)
  have H₃ := eventually_mul_rpow_neg_le (show 0 < hsc.delta/2-ε by linarith)
    (mul_nonneg hC hM) (by norm_num : (0:ℝ)<1)
  have H₄ := eventually_mul_rpow_neg_le hδ hB (by norm_num : (0:ℝ)<1)
  filter_upwards [HM,HE,HB,H₁,H₂,H₃,H₄,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (1:ℕ)] with N hm he hb h₁ h₂ h₃ h₄ hp hbasic hN z hz c L ν
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hpow : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  obtain ⟨_,hh,_,_,_,_,_⟩ := hp z hz
  obtain ⟨_,hc,hL,hν,_,_,_,_,_⟩ := hbasic z hz
  let X := (c^(-1+d₀)+L^3*c^(-2+d₀))/((N:ℝ)*ν)
  have hX : 0 ≤ X := by dsimp [X,c,L,ν]; positivity
  have hXb : X ≤ M*(N:ℝ)^(-(hsc.delta-ε)) := hm z hz
  have hRa (a b : ℝ) : (N:ℝ)^a*(N:ℝ)^b = (N:ℝ)^(a+b) := (Real.rpow_add hn₀ a b).symm
  refine ⟨?_,?_,?_⟩
  · have H : 1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε) ≤ (1+C+K*C)*(N:ℝ)^ε := by
      nlinarith only [hpow]
    calc
      _ ≤ ((1+C+K*C)*(N:ℝ)^ε)*(M*(N:ℝ)^(-(hsc.delta-ε))) :=
        mul_le_mul H hXb hX (by positivity)
      _ = ((1+C+K*C)*M)*(N:ℝ)^(-(hsc.delta-2*ε)) := by
        rw [show -(hsc.delta-2*ε) = ε+-(hsc.delta-ε) by ring,← hRa]
        ring
      _ ≤ _ := h₁
  · have hLh : L ≤ (sc z).h N :=
      (hb z hz).trans (mul_le_of_le_one_left hh.le h₄)
    calc
      _ ≤ C*(N:ℝ)^ε*L := div_le_self (by dsimp [L]; positivity) hn
      _ ≤ C*(N:ℝ)^ε*(E*(N:ℝ)^(-hsc.delta)) :=
        mul_le_mul_of_nonneg_left (hLh.trans (by simpa only [mul_one] using he z hz)) (by positivity)
      _ = (C*E)*(N:ℝ)^(-(hsc.delta-ε)) := by
        rw [show -(hsc.delta-ε) = ε + -hsc.delta by ring,← hRa]
        ring
      _ ≤ _ := h₂
  · have hmin : c^(-1+d₀)/((N:ℝ)*ν) ≤ X := by
      apply div_le_div_of_nonneg_right
      · exact le_add_of_nonneg_right (by dsimp [c,L]; positivity)
      · dsimp [ν]; positivity
    calc
      _ = C*(c^(-1+d₀)/((N:ℝ)*ν)) := by ring
      _ ≤ C*(M*(N:ℝ)^(-(hsc.delta-ε))) := mul_le_mul_of_nonneg_left (hmin.trans hXb) hC
      _ = ((C*M)*(N:ℝ)^(-(hsc.delta/2-ε)))*(N:ℝ)^(-(hsc.delta/2)) := by
        rw [show -(hsc.delta-ε) = -(hsc.delta/2-ε)+ -(hsc.delta/2) by ring,← hRa]
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) h₃

end RieszChaos.ProofsB
