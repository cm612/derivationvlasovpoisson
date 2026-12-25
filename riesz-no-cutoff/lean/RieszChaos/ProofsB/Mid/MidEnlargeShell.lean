module

public import RieszChaos.ProofsB.Mid.MidVariation

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false

/-- A common velocity shift changes every active shell [r,2r] with r≥c
into [r/2, 4r] under the smallness conclusion of N3. The singular
weight is controlled at the new location at cost 2^p. -/
theorem mid_enlarge_shell {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ K : ℝ,0≤K ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→s+L≤T+1→
      ∀ u∈Icc 0 L,∀ x y v w a : Pos,∀ c r p : ℝ,0<c→c≤r→0≤p→
      K*L^3*‖a‖≤c/2 →
      let Y := (Φ (s+u) s (x,v)).1-(Φ (s+u) s (y,w)).1
      let Y' := (Φ (s+u) s (x,v+a)).1-(Φ (s+u) s (y,w+a)).1
      r≤‖Y‖→‖Y‖≤2*r→
      r/2≤‖Y'‖ ∧ ‖Y'‖≤4*r ∧ ‖Y‖^(-p)≤2^p*‖Y'‖^(-p) := by
  obtain ⟨K,hK,H⟩ := mid_common_velocity_variation hbase hframe
  refine ⟨K,hK,?_⟩
  intro s hs L hL htime u hu x y v w a c r p hc hcr hp hsmall Y Y' hYl hYu
  have hdiff : ‖Y'-Y‖≤c/2 := by
    have h := (H s hs (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩ x y v w a).1
    change ‖Y'-Y‖≤c/2
    rw [add_sub_cancel_left] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1 hu.2 3) hK) (norm_nonneg _)).trans hsmall)
  have h₁ : ‖Y'‖≤‖Y‖+c/2 := by
    have hh := norm_add_le (Y'-Y) Y
    rw [sub_add_cancel] at hh
    linarith
  have h₂ : ‖Y‖≤‖Y'‖+c/2 := by
    have hh := norm_sub_le Y' (Y'-Y)
    rw [sub_sub_cancel] at hh
    linarith
  refine ⟨by linarith,by linarith,?_⟩
  have hY0 : 0<‖Y‖ := hc.trans_le (hcr.trans hYl)
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0<‖Y'‖ by linarith) (show ‖Y'‖≤2*‖Y‖ by linarith) (neg_nonpos.mpr hp)
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hY0.le] at hpow
  have hh := mul_le_mul_of_nonneg_left hpow (show 0≤(2:ℝ)^p by positivity)
  rw [←mul_assoc,←Real.rpow_add (by norm_num : 0<(2:ℝ)),add_neg_cancel,Real.rpow_zero,one_mul] at hh
  exact hh

end RieszChaos.ProofsB
