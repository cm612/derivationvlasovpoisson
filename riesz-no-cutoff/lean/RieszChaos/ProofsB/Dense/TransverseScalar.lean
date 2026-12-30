module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A quantitative transverse score difference from boundedness alone -/

@[expose] public section
namespace RieszChaos.Proofs
open Set

/-- The two restrictions of the base log density along parallel lines
separated by (R,-2R,0), in direction (2,1,0). Bounded perturbations
cannot cancel their uniform transverse difference. This avoids a
compactness argument to choose the velocity boxes. -/
noncomputable def dense_transverse_trace (R : ℝ) (u v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -Real.sqrt (1+(R+2*s)^2+s^2)+Real.sqrt (1+(2*s)^2+(2*R+s)^2)+u s-v s

theorem dense_transverse_scalar (A : ℝ) (hA : 0 ≤ A)
    (u v : ℝ → ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (bu : ∀ q, |u q|≤A) (bv : ∀ q, |v q|≤A) :
    let a := 32*(A+1)
    let R := 100*a
    ∃ s ∈ Ioo (-a) a, deriv (dense_transverse_trace R u v) s ≤ -(1:ℝ)/8 := by
  dsimp only
  let a := 32*(A+1)
  let R := 100*a
  let p (s : ℝ) := Real.sqrt (1+(R+2*s)^2+s^2)
  let q (s : ℝ) := Real.sqrt (1+(2*s)^2+(2*R+s)^2)
  have ha : 1≤a := by dsimp [a]; linarith only [hA]
  have ha₀ := zero_lt_one.trans_le ha
  have hR : 0<R := by dsimp [R]; positivity
  have hpa : p a≤5*R/4 := by
    dsimp [p]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    dsimp [R]
    nlinarith only [mul_le_mul_of_nonneg_right ha ha₀.le,ha]
  have hpm : p (-a)≤5*R/4 := by
    dsimp [p]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    dsimp [R]
    nlinarith only [mul_le_mul_of_nonneg_right ha ha₀.le,ha]
  have hqa : 7*R/4≤q a := by
    dsimp [q,R]
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith only [sq_nonneg a]
  have hqm : 7*R/4≤q (-a) := by
    dsimp [q,R]
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith only [sq_nonneg a]
  have hp₀ (s : ℝ) : 0<p s := by dsimp [p]; positivity
  have hq₀ (s : ℝ) : 0<q s := by dsimp [q]; positivity
  have hpeq : (p a-p (-a))*(p a+p (-a))=8*R*a := by
    have hs (s : ℝ) : (p s)^2 = 1+(R+2*s)^2+s^2 := Real.sq_sqrt (by positivity)
    nlinarith only [hs a,hs (-a)]
  have hqeq : (q a-q (-a))*(q a+q (-a))=8*R*a := by
    have hs (s : ℝ) : (q s)^2 = 1+(2*s)^2+(2*R+s)^2 := Real.sq_sqrt (by positivity)
    nlinarith only [hs a,hs (-a)]
  have hpD : 3*a ≤ p a-p (-a) := by
    have H : (3*a)*(p a+p (-a)) ≤ (p a-p (-a))*(p a+p (-a)) := calc
      _ ≤ 3*a*(5*R/4+5*R/4) := mul_le_mul_of_nonneg_left (add_le_add hpa hpm) (by positivity)
      _ ≤ 8*R*a := by nlinarith only [mul_nonneg hR.le ha₀.le]
      _ = _ := hpeq.symm
    exact le_of_mul_le_mul_right H (add_pos (hp₀ _) (hp₀ _))
  have hqD : q a-q (-a) ≤ 5*a/2 := by
    have H : (q a-q (-a))*(q a+q (-a)) ≤ (5*a/2)*(q a+q (-a)) := calc
      _ = 8*R*a := hqeq
      _ ≤ (5*a/2)*(7*R/4+7*R/4) := by nlinarith only [mul_nonneg hR.le ha₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hqa hqm) (by positivity)
    exact le_of_mul_le_mul_right H (add_pos (hq₀ _) (hq₀ _))
  let g := dense_transverse_trace R u v
  have hd : Differentiable ℝ g := by
    have hp' : Differentiable ℝ p := by
      apply Differentiable.sqrt (by fun_prop)
      intro s
      positivity
    have hq' : Differentiable ℝ q := by
      apply Differentiable.sqrt (by fun_prop)
      intro s
      positivity
    exact ((hp'.neg.add hq').add hu).sub hv
  have hslope : (g a-g (-a))/(a-(-a))≤-(1:ℝ)/8 := by
    apply (div_le_iff₀ (by linarith only [ha₀] : 0<a-(-a))).2
    change (-p a+q a+u a-v a)-(-p (-a)+q (-a)+u (-a)-v (-a))≤_
    linarith only [hpD,hqD,(abs_le.mp (bu a)).2,(abs_le.mp (bu (-a))).1,
      (abs_le.mp (bv a)).1,(abs_le.mp (bv (-a))).2,show a=32*(A+1) from rfl,hA]
  obtain ⟨s,hs,h⟩ := exists_deriv_eq_slope g (show -a<a by linarith only [ha₀])
    hd.continuous.continuousOn hd.differentiableOn
  exact ⟨s,hs,h.le.trans hslope⟩

end RieszChaos.Proofs
