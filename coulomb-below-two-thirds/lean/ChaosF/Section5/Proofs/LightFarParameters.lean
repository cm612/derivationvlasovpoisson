module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- A sufficiently small multiple of the smaller Bernstein exponent
works simultaneously for the variance and the uniform kernel cap. -/
theorem light_far_threshold (N y B C : ℝ) (hN : 0 < N) (hy : 0 < y)
    (hB : 0 < B) (hC : 0 < C) :
    let lam := min (N*y*B^2) (N*y^2*B)/(1000*C)
    0 < lam ∧
      3*(Real.sqrt (2*(C/(N*y))*lam)+2*(C/(N*y^2))*lam) ≤ B := by
  intro lam
  have hlam : 0 < lam := div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hl1 : lam ≤ (N*y*B^2)/(1000*C) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hl2 : lam ≤ (N*y^2*B)/(1000*C) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hv : 2*(C/(N*y))*lam ≤ (B/6)^2 := by
    calc
      _ ≤ 2*(C/(N*y))*((N*y*B^2)/(1000*C)) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = B^2/500 := by field_simp [hN.ne',hy.ne',hC.ne']; ring
      _ ≤ _ := by nlinarith [sq_nonneg B]
  have hb : 2*(C/(N*y^2))*lam ≤ B/6 := by
    calc
      _ ≤ 2*(C/(N*y^2))*((N*y^2*B)/(1000*C)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = B/500 := by field_simp [hN.ne',hy.ne',hC.ne']; ring
      _ ≤ _ := by linarith
  exact ⟨hlam, by linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hv⟩]⟩

/-- The separated-tuple count at confidence exp(-a p). The ceiling
is kept explicitly, so this also covers the regime where one
exceptional grid point already violates the threshold. -/
theorem light_far_confidence (a p lam M : ℝ) (ha : 0 < a) (hp : 1 ≤ p)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hM' : 6*M ≤ Real.exp (lam/2)) :
    ∃ n : ℕ,n=⌈2*(a+2)*p/lam⌉₊ ∧ 1 ≤ n ∧ (n:ℝ) ≤ 1+2*(a+2)*p/lam ∧
      6*(6*M)^n*Real.exp (-(n*lam)) ≤ Real.exp (-a*p) := by
  let s := 2*(a+2)*p/lam
  let n := ⌈s⌉₊
  have hs : 0 < s := by positivity
  have hn0 : s ≤ (n:ℝ) := Nat.le_ceil _
  have hn1 : 1 ≤ n := by
    have hnpos : 0 < (n:ℝ) := hs.trans_le hn0
    have : 0 < n := by exact_mod_cast hnpos
    omega
  have hn2 : (n:ℝ) ≤ 1+s := by
    have he := Nat.ceil_lt_add_one hs.le
    dsimp [n]
    linarith
  have hnlam : 2*(a+2)*p ≤ (n:ℝ)*lam := (div_le_iff₀ hlam).mp hn0
  have h6 : (6:ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2:ℝ)) 4
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have hMp : (6*M)^n ≤ Real.exp ((n:ℝ)*(lam/2)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) hM' n
  refine ⟨n,rfl,hn1,hn2,?_⟩
  calc
    _ ≤ Real.exp 2*Real.exp ((n:ℝ)*(lam/2))*Real.exp (-(n*lam)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h6 hMp (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (2+(n:ℝ)*(lam/2)-(n:ℝ)*lam) := by
      rw [←Real.exp_add,←Real.exp_add,sub_eq_add_neg]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith only [hnlam,hp]

/-- The number of selected centres, not the auxiliary tuple size,
is bounded without any rounding loss. -/
theorem light_far_centres (a p lam : ℝ)
    (c : ℕ) (hc : c < ⌈2*(a+2)*p/lam⌉₊) :
    (c:ℝ) ≤ 2*(a+2)*p/lam := by
  exact le_of_lt ((Nat.lt_ceil).mp hc)

/-- The conditional mean of every selected shell remains small
even after summing over all coordinates of the separated tuple. -/
theorem light_far_tuple_mean (a p lam y q C : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hsmall : 2*(a+2)*p/lam*y^3 ≤ 1)
    (n : ℕ) (hn : (n:ℝ) ≤ 1+2*(a+2)*p/lam) :
    (n:ℝ)*(C*q*y/2) ≤ C*q/y^2 := by
  have hy3 : y^3 ≤ 1 := by nlinarith [pow_le_pow_left₀ hy.le hy1 3]
  have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ y^3 by positivity)
  have hn3 : (n:ℝ)*y^3 ≤ 2 := by nlinarith only [h,hy3,hsmall]
  have hmul := mul_le_mul_of_nonneg_left hn3 (show 0 ≤ C*q by positivity)
  apply (le_div_iff₀ (sq_pos_of_pos hy)).2
  calc
    (n:ℝ)*(C*q*y/2)*y^2 = C*q*((n:ℝ)*y^3)/2 := by ring
    _ ≤ C*q := by linarith

/-- Conversion of the reciprocal of the smaller Bernstein exponent
to the two separate reciprocal terms of the manuscript. -/
theorem light_far_reciprocal (N y B : ℝ) (hN : 0 < N) (hy : 0 < y)
    (hB : 0 < B) :
    1/min (N*y*B^2) (N*y^2*B) ≤
      1/(N*y*B^2)+1/(N*y^2*B) := by
  by_cases h : N*y*B^2 ≤ N*y^2*B
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (le_of_not_ge h)]
    exact le_add_of_nonneg_left (by positivity)

/-- At the top shell threshold the separated tuple size is one:
both the quadratic and the linear Bernstein exponents are at
least D times the likelihood parameter. -/
theorem light_far_top_exponent (N y p D : ℝ) (hN : 0<N) (hy : 0<y)
    (hp : 0≤p) (hD : 1≤D) :
    let B := D*(Real.sqrt (p/(N*y))+p/(N*y^2))
    D*p ≤ min (N*y*B^2) (N*y^2*B) := by
  intro B
  have hD0 : 0≤D := by linarith
  have hsq0 : 0≤p/(N*y) := by positivity
  have hsq := Real.sq_sqrt hsq0
  have hB1 : D*Real.sqrt (p/(N*y))≤B := by
    unfold B
    nlinarith [show 0≤D*(p/(N*y^2)) by positivity]
  have hB2 : D*(p/(N*y^2))≤B := by
    unfold B
    nlinarith [show 0≤D*Real.sqrt (p/(N*y)) by positivity]
  refine le_min ?_ ?_
  · have hBsq := pow_le_pow_left₀ (show 0≤D*Real.sqrt (p/(N*y)) by positivity) hB1 2
    calc
      D*p ≤ D^2*p := by nlinarith only [mul_nonneg (show 0≤D-1 by linarith) (show 0≤D*p by positivity)]
      _ = N*y*(D*Real.sqrt (p/(N*y)))^2 := by rw [mul_pow,hsq]; field_simp [hN.ne',hy.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hBsq (by positivity)
  · calc
      D*p = N*y^2*(D*(p/(N*y^2))) := by field_simp [hN.ne',hy.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (by positivity)

end ChaosF.Proofs
