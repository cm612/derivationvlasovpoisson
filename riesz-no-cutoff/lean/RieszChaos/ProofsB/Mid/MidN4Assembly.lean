module

public import RieszChaos.ProofsB.Mid.MidProjectionNorm
public import RieszChaos.Estimates.MidScaleBasic
public import RieszChaos.Setting.Measures

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Exact scale assembly of N4. The four analytic inputs are in
the raw unshifted-product law. The projection estimate gives the
manuscript's quantity midU, with no polynomial loss. The uniform
loss coefficient may be any nonnegative number (including N^η). -/
theorem mid_N4_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1≤N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hB : 0<sc.B N) (hL : 0<sc.L N)
    (V : Phase→Phase→Phase→ℝ)
    (hm : Measurable (fun p : Phase×Phase×Phase=>V p.1 p.2.1 p.2.2))
    {B C : ℝ} (hB0 : 0≤B) (hC : 0≤C)
    (hb : ∀ i j k,|V i j k|≤B) (hj : ∀ i k,∫ j,V i j k ∂μ=0)
    (hfull : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤
      (C*(midG sc N*midC2 sc N/sc.L N))^2)
    (hi : (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(Real.sqrt (sc.h N)*sc.r N^sc.d*sc.L N*(sc.B N)^sc.d+
        midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hk : (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hJ : (∫ j,midProjIK μ V j^2 ∂μ)≤
      (C*(midM1 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2) :
    ∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤ 480*(C*midU sc N)^2 := by
  let n : ℝ := N
  have hn : 0<n := by unfold n; exact_mod_cast (show 0<N by omega)
  have hs : 0<Real.sqrt n := Real.sqrt_pos_of_pos hn
  let a := midG sc N*midC2 sc N/(Real.sqrt n*sc.L N)
  let b := Real.sqrt (sc.h N)*sc.r N^sc.d*sc.L N*(sc.B N)^sc.d
  let c := midM2 sc N*(sc.B N)^(2*sc.d)/n
  let d := midM1 sc N*(sc.B N)^(2*sc.d)/Real.sqrt n
  have ha : 0≤a := by unfold a midG midC2; positivity
  have hb' : 0≤b := by unfold b; positivity
  have hc : 0≤c := by unfold c midM2 midG; positivity
  have hd : 0≤d := by unfold d midM1 midD; positivity
  have hU : midU sc N=a+b+c+d := by
    unfold midU a b c d n
    ring
  have hfull' : n⁻¹*(C*(midG sc N*midC2 sc N/sc.L N))^2=(C*a)^2 := by
    unfold a
    have H : Real.sqrt n ^2=n := Real.sq_sqrt hn.le
    field_simp
    rw [H]; ring
  have hJ' : n*(C*(midM1 sc N*(sc.B N)^(2*sc.d)/n))^2=(C*d)^2 := by
    unfold d
    have H : Real.sqrt n ^2=n := Real.sq_sqrt hn.le
    field_simp
    rw [H]; ring
  have H := mid_projection_raw_moment hN hm hB0 hb hj
  refine H.trans ?_
  change 240*(n⁻¹*(∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))+
        (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))+
        (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))+
        n*(∫ j,midProjIK μ V j^2 ∂μ))≤_
  have hf := mul_le_mul_of_nonneg_left hfull (show 0≤n⁻¹ by positivity)
  change n⁻¹*_≤n⁻¹*(C*(midG sc N*midC2 sc N/sc.L N))^2 at hf
  rw [hfull'] at hf
  have hj' := mul_le_mul_of_nonneg_left hJ hn.le
  change n*_≤n*(C*(midM1 sc N*(sc.B N)^(2*sc.d)/n))^2 at hj'
  rw [hJ'] at hj'
  have hi' : (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(C*(b+c))^2 := hi
  have hk' : (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤(C*c)^2 := hk
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hf hi') hk') hj') (by norm_num : (0:ℝ)≤240)).trans ?_
  rw [hU]
  have hsum : a+b+c+d≥0 := by positivity
  have hCa := mul_nonneg hC ha
  have hCb := mul_nonneg hC hb'
  have hCc := mul_nonneg hC hc
  have hCd := mul_nonneg hC hd
  have h1 := pow_le_pow_left₀ hCa (mul_le_mul_of_nonneg_left (show a≤a+b+c+d by linarith) hC) 2
  have h2 := pow_le_pow_left₀ (show 0≤C*(b+c) by positivity) (mul_le_mul_of_nonneg_left (show b+c≤a+b+c+d by linarith) hC) 2
  have h3 := pow_le_pow_left₀ hCc (mul_le_mul_of_nonneg_left (show c≤a+b+c+d by linarith) hC) 2
  have h4 := pow_le_pow_left₀ hCd (mul_le_mul_of_nonneg_left (show d≤a+b+c+d by linarith) hC) 2
  have hcross : (C*a)^2+(C*(b+c))^2+(C*d)^2≤(C*(a+b+c+d))^2 := by
    nlinarith only [mul_nonneg hCa (add_nonneg hCb hCc),mul_nonneg hCa hCd,mul_nonneg (add_nonneg hCb hCc) hCd]
  nlinarith only [hcross,h3]

end RieszChaos.ProofsB
