module

public import RieszChaos.ProofsB.Mid.MidN8ForceActual
public import RieszChaos.ProofsB.Mid.MidN4Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N8 mutual outer force: only the full kernel needs the pointwise
B^(-2+d) force bound. Its proper projections use the same weighted
rows as N4, here explicit. The full-kernel variance gains N^-1/2,
giving exactly the N^-3/2 term in mid3. -/
theorem mid_N8_mutual {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1≤N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hB : 0<sc.B N) (hL : 0<sc.L N)
    (V : Phase→Phase→Phase→ℝ)
    (hm : Measurable (fun p : Phase×Phase×Phase=>V p.1 p.2.1 p.2.2))
    {B C : ℝ} (hB0 : 0≤B) (hC : 0≤C)
    (hb : ∀ i j k,|V i j k|≤B) (hj : ∀ i k,∫ j,V i j k ∂μ=0)
    (hfull : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤
      (C*(midM2 sc N*midC2 sc N*sc.B N^(-2+sc.d)/(N:ℝ)))^2)
    (hi : (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hk : (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤
      (C*(midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2)
    (hJ : (∫ j,midProjIK μ V j^2 ∂μ)≤
      (C*(midM1 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)))^2) :
    ∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ)≤
        960*(C*(midU sc N+(N:ℝ)^(-(3:ℝ)/2)*midM2 sc N*midC2 sc N*sc.B N^(-2+sc.d)))^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let F := (N:ℝ)^(-(3:ℝ)/2)*midM2 sc N*midC2 sc N*sc.B N^(-2+sc.d)
  let Q := midU sc N + F
  let v := midM2 sc N*(sc.B N)^(2*sc.d)/(N:ℝ)
  let w := midM1 sc N*(sc.B N)^(2*sc.d)/Real.sqrt (N:ℝ)
  have hF : 0≤F := by unfold F midM2 midG midC2; positivity
  have hv : 0≤v := by unfold v midM2 midG; positivity
  have hw : 0≤w := by unfold w midM1 midD; positivity
  have hU : v+w ≤ midU sc N := by
    have he : midU sc N=midG sc N*midC2 sc N/(Real.sqrt (N:ℝ)*sc.L N)+
       Real.sqrt (sc.h N)*sc.r N^sc.d*sc.L N*sc.B N^sc.d+v+w := by unfold midU v w; ring
    rw [he]
    have h1 : 0 ≤ midG sc N*midC2 sc N/(Real.sqrt (N:ℝ)*sc.L N) := by unfold midG midC2; positivity
    have h2 : 0≤Real.sqrt (sc.h N)*sc.r N^sc.d*sc.L N*sc.B N^sc.d := by positivity
    linarith
  have hfull' : (N:ℝ)⁻¹*(C*(midM2 sc N*midC2 sc N*sc.B N^(-2+sc.d)/(N:ℝ)))^2=(C*F)^2 := by
    have he : (N:ℝ)^(-(3:ℝ)/2)=(Real.sqrt (N:ℝ)*(N:ℝ))⁻¹ := by
      rw [show -(3:ℝ)/2 = -((1:ℝ)/2+1) by ring, Real.rpow_neg hn.le, Real.rpow_add hn, Real.rpow_one, Real.sqrt_eq_rpow]
    unfold F
    rw [he]
    have H := Real.sq_sqrt hn.le
    field_simp
    rw [H]
    ring
  have hJ' : (N:ℝ)*(C*(midM1 sc N*sc.B N^(2*sc.d)/(N:ℝ)))^2=(C*w)^2 := by
    unfold w
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  have H := mid_projection_raw_moment (μ:=μ) hN hm hB0 hb hj
  refine H.trans ?_
  have hf := mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr hn.le)
  rw [hfull'] at hf
  have hJ'' := mul_le_mul_of_nonneg_left hJ hn.le
  rw [hJ'] at hJ''
  have Hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hf hi) hk) hJ'') (show (0:ℝ)≤240 by norm_num)
  refine Hsum.trans ?_
  change 240*((C*F)^2+(C*v)^2+(C*v)^2+(C*w)^2)≤960*(C*Q)^2
  have hqF : F≤Q := by unfold Q; linarith
  have hqv : v≤Q := by unfold Q; linarith
  have hqw : w≤Q := by unfold Q; linarith
  have H1 := pow_le_pow_left₀ (mul_nonneg hC hF) (mul_le_mul_of_nonneg_left hqF hC) 2
  have H2 := pow_le_pow_left₀ (mul_nonneg hC hv) (mul_le_mul_of_nonneg_left hqv hC) 2
  have H3 := pow_le_pow_left₀ (mul_nonneg hC hw) (mul_le_mul_of_nonneg_left hqw hC) 2
  linarith

end RieszChaos.ProofsB
