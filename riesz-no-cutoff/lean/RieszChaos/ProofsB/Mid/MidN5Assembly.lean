module

public import RieszChaos.ProofsB.Mid.MidN4Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- N5: same exact projection accounting for the translated derivatives
of F and p, with prefactor L/h and the direct i-projection G B^(1+d).
The scale statement keeps the actual additional term of eq:mid2. -/
theorem mid_N5_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1≤N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hB : 0<sc.B N) (hL : 0<sc.L N)
    (V : Phase→Phase→Phase→ℝ)
    (hm : Measurable (fun p : Phase×Phase×Phase=>V p.1 p.2.1 p.2.2))
    {B C : ℝ} (hB0 : 0≤B) (hC : 0≤C)
    (hb : ∀ i j k,|V i j k|≤B) (hj : ∀ i k,∫ j,V i j k ∂μ=0)
    (hfull : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤
      (C*(midG sc N*midC2 sc N/sc.L N))^2)
    (hi : (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(midG sc N*(sc.B N)^(1+sc.d)+midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hk : (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hJ : (∫ j,midProjIK μ V j^2 ∂μ)≤
      (C*(midM1 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2) :
    ∫ Z : Fin N→Phase,((sc.L N/sc.h N)*(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k))))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤
      480*(C*(sc.L N/sc.h N)*(midU sc N+midG sc N*(sc.B N)^(1+sc.d)))^2 := by
  let n : ℝ := N
  have hn : 0<n := by unfold n; exact_mod_cast (show 0<N by omega)
  have hs : 0<Real.sqrt n := Real.sqrt_pos_of_pos hn
  let a := midG sc N*midC2 sc N/(Real.sqrt n*sc.L N)
  let b := midG sc N*(sc.B N)^(1+sc.d)
  let c := midM2 sc N*(sc.B N)^(2*sc.d)/n
  let d := midM1 sc N*(sc.B N)^(2*sc.d)/Real.sqrt n
  let e := Real.sqrt (sc.h N)*sc.r N^sc.d*sc.L N*(sc.B N)^sc.d
  have ha : 0≤a := by unfold a midG midC2; positivity
  have hb' : 0≤b := by unfold b midG; positivity
  have hc : 0≤c := by unfold c midM2 midG; positivity
  have hd : 0≤d := by unfold d midM1 midD; positivity
  have he : 0≤e := by unfold e; positivity
  have hU : midU sc N+b=a+b+c+d+e := by unfold midU a b c d e n; ring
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
  have hf := mul_le_mul_of_nonneg_left hfull (show 0≤n⁻¹ by positivity)
  change n⁻¹*_≤n⁻¹*(C*(midG sc N*midC2 sc N/sc.L N))^2 at hf
  rw [hfull'] at hf
  have hj' := mul_le_mul_of_nonneg_left hJ hn.le
  change n*_≤n*(C*(midM1 sc N*(sc.B N)^(2*sc.d)/n))^2 at hj'
  rw [hJ'] at hj'
  have hi' : (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(C*(b+c))^2 := hi
  have hk' : (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤(C*c)^2 := hk
  have H' := H.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hf hi') hk') hj') (by norm_num : (0:ℝ)≤240))
  have hcross : (C*a)^2+(C*(b+c))^2+(C*d)^2≤(C*(a+b+c+d+e))^2 := by
    have h₁ := mul_nonneg hC ha
    have h₂ : 0≤C*(b+c) := by positivity
    have h₃ := mul_nonneg hC hd
    have h₄ := mul_nonneg hC he
    nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,mul_nonneg h₂ h₃,
      mul_nonneg h₁ h₄,mul_nonneg h₂ h₄,mul_nonneg h₃ h₄,sq_nonneg (C*e)]
  have hc' := pow_le_pow_left₀ (mul_nonneg hC hc)
    (mul_le_mul_of_nonneg_left (show c≤a+b+c+d+e by linarith) hC) 2
  have H'' : 240*((C*a)^2+(C*(b+c))^2+(C*c)^2+(C*d)^2)≤480*(C*(a+b+c+d+e))^2 := by
    nlinarith only [hcross,hc']
  have Hfinal := mul_le_mul_of_nonneg_left (H'.trans H'') (sq_nonneg (sc.L N/sc.h N))
  have heq : (sc.L N/sc.h N)^2*(480*(C*(a+b+c+d+e))^2)=
      480*(C*(sc.L N/sc.h N)*(midU sc N+midG sc N*(sc.B N)^(1+sc.d)))^2 := by
    rw [←hU]
    unfold b
    ring
  have Hlast := Hfinal.trans_eq heq
  simpa only [mul_pow,integral_const_mul] using Hlast

end RieszChaos.ProofsB
