module
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.Mid.MidN9TailBudget
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- The physical common translation smallness requirement is uniform
even when d is replaced by a fixed exponent d₀. Its loss is paid
inside the existing strictly positive power margin, not by an
additional assumption. -/
theorem mid_uniform_shift_threshold {K : Set ℝ} {sc : ℝ→MidScales}
    (h : ShellMidScaleData K sc) {d₀ A ε : ℝ}
    (hε : 0<ε) (hεd : ε<h.delta)
    (Hpow : ∀ N : ℕ,1≤N→∀ z∈K,∀ x : ℝ,(N:ℝ)^(-A)≤x→x≤1→x^(d₀-(sc z).d)≤(N:ℝ)^ε)
    (Hlower : ∀ᶠ N : ℕ in atTop,∀ z∈K,(N:ℝ)^(-A)≤(sc z).c N)
    {C D : ℝ} (hC : 0≤C) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,∀ z∈K,
      C*(((sc z).c N^(-1+d₀)+(sc z).L N^3*(sc z).c N^(-2+d₀))/((N:ℝ)*(sc z).nu N))≤D := by
  obtain ⟨M,hM,HM⟩ := h.mid0_first
  have Hsmall := eventually_mul_rpow_neg_le (show 0<h.delta-ε by linarith) (mul_nonneg hC hM) hD
  filter_upwards [HM,Hsmall,Hlower,shellMidScaleData_eventually_basic h,eventually_ge_atTop (1:ℕ)] with N hm hsmall hl hb hn z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hc1 := hcB.trans (hBL.trans hL1)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  let c := (sc z).c N
  let L := (sc z).L N
  let ν := (sc z).nu N
  let d := (sc z).d
  have Hp := Hpow N hn z hz c (hl z hz) hc1
  have hpow (a : ℝ) : c^(a+d₀)≤(N:ℝ)^ε*c^(a+d) := by
    rw [show a+d₀=(d₀-d)+(a+d) by ring,Real.rpow_add hc]
    exact mul_le_mul_of_nonneg_right Hp (by positivity)
  have Hnum : c^(-1+d₀)+L^3*c^(-2+d₀)≤(N:ℝ)^ε*(c^(-1+d)+L^3*c^(-2+d)) := by
    calc _ ≤ (N:ℝ)^ε*c^(-1+d)+L^3*((N:ℝ)^ε*c^(-2+d)) := add_le_add (hpow (-1)) (mul_le_mul_of_nonneg_left (hpow (-2)) (by positivity))
      _ = _ := by ring
  change C*((c^(-1+d₀)+L^3*c^(-2+d₀))/((N:ℝ)*ν))≤D
  calc
    _ ≤ C*((N:ℝ)^ε*mid0First (sc z) N) := by
      apply mul_le_mul_of_nonneg_left _ hC
      unfold mid0First
      change _≤(N:ℝ)^ε*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right Hnum (by positivity)
    _ ≤ C*((N:ℝ)^ε*(M*(N:ℝ)^(-h.delta))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hm z hz) (by positivity)) hC
    _ = (C*M)*(N:ℝ)^(-(h.delta-ε)) := by rw [show -(h.delta-ε)=ε+(-h.delta) by ring,Real.rpow_add hn0]; ring
    _ ≤ D := by simpa using hsmall
end RieszChaos.ProofsB
