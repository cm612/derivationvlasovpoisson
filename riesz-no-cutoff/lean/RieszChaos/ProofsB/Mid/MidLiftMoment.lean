module

public import RieszChaos.ProofsB.Mid.MidTupleLift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- A kernel lifted by m unused initial slots. -/
def midLift {X : Type} {n : ℕ} (f : (Fin n→X)→ℝ) : (m : ℕ)→(Fin (n+m)→X)→ℝ
  | 0 => f
  | m+1 => fun z=>midLift f m (fun a=>z a.succ)

/-- Exact falling-factorial multiplicity of adding unused slots. -/
def midLiftFactor (N n : ℕ) : ℕ→ℕ
  | 0 => 1
  | m+1 => (N-(n+m))*midLiftFactor N n m

theorem mid_lift_sum {X : Type} {N n : ℕ} (f : (Fin n→X)→ℝ) (m : ℕ) (Z : Fin N→X) :
    (∑ p : Fin (n+m)→Fin N,beTuple (midLift f m) p Z)=
      (midLiftFactor N n m:ℝ)*(∑ p : Fin n→Fin N,beTuple f p Z) := by
  induction m with
  | zero => simp [midLift,midLiftFactor]
  | succ m ih =>
    change (∑ p : Fin (n+m+1)→Fin N,beTuple (fun z=>midLift f m (fun a=>z a.succ)) p Z)=_
    rw [mid_tuple_lift_one,ih,midLiftFactor,Nat.cast_mul,mul_assoc]

theorem mid_lift_factor_le (N n m : ℕ) : midLiftFactor N n m≤N^m := by
  induction m with
  | zero => simp [midLiftFactor]
  | succ m ih =>
    rw [midLiftFactor,pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- Squared bound for every lifted fully-centered tuple. The exponent
n+2m is exact: N^n for the active coordinates and N^(2m) for the
multiplicity of unused coordinates. -/
theorem mid_lifted_tuple_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N n : ℕ} (m : ℕ) (f : (Fin n→X)→ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun x=>f x^2) (Measure.pi fun _ : Fin n=>μ))
    (hc : ∀ (a : Fin n) (y : Fin n→X),∫ x,f (Function.update y a x) ∂μ=0) :
    ∫ Z : Fin N→X,(∑ p : Fin (n+m)→Fin N,beTuple (midLift f m) p Z)^2
      ∂(Measure.pi fun _ : Fin N=>μ)≤
      (Nat.factorial n:ℝ)*(N:ℝ)^(n+2*m)*(∫ z,f z^2 ∂(Measure.pi fun _ : Fin n=>μ)) := by
  simp_rw [mid_lift_sum,mul_pow,integral_const_mul]
  have H := be_tuple_sum_sq_le (μ:=μ) (N:=N) hf hf2 hc
  refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans ?_
  have hh : (midLiftFactor N n m:ℝ)≤(N:ℝ)^m := by exact_mod_cast mid_lift_factor_le N n m
  have hh' := pow_le_pow_left₀ (show 0≤(midLiftFactor N n m:ℝ) by positivity) hh 2
  have hpos : 0≤∫ z,f z^2 ∂(Measure.pi fun _ : Fin n=>μ) := integral_nonneg (fun _=>sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
  rw [←pow_mul,pow_add]
  ring_nf

end RieszChaos.ProofsB
