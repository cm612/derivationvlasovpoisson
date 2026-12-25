module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open scoped ENNReal

/-- A single moment order proportional to p absorbs all shell,
array, and kernel tests at the joint confidence needed by OffGood. -/
theorem cur_shift_confidence_scale {N : ℕ} (hN : 2≤N) (a : ℝ) (ha : 0<a)
    (hlog : logScale N≤likelihoodScale N) (k : ℕ) (hk : (k:ℝ)≤64*logScale N) :
    let p := likelihoodScale N
    let n := ⌈(2*a+100)*p⌉₊
    1≤n ∧ (n:ℝ)≤(2*a+101)*p ∧
      (k:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ)))≤ENNReal.ofReal (Real.exp (-2*a*p)) := by
  intro p n
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hn (by norm_num [likelihoodScale,eta])
  have hx : 0<(2*a+100)*p := by positivity
  have hn0 : 1≤n := by
    have H := Nat.le_ceil ((2*a+100)*p)
    change (2*a+100)*p≤(n:ℝ) at H
    by_contra! h
    have : n=0 := by omega
    rw [this,Nat.cast_zero] at H
    linarith
  have hn' : (n:ℝ)≤(2*a+101)*p := by
    have H := Nat.ceil_lt_add_one hx.le
    change (n:ℝ)<(2*a+100)*p+1 at H
    nlinarith
  refine ⟨hn0,hn',?_⟩
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hkp : (k:ℝ)≤64*p := hk.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hke : (k:ℝ)≤Real.exp (100*p) := hkp.trans (by linarith [Real.add_one_le_exp (100*p)])
  calc
    _ ≤ Real.exp (100*p)*Real.exp (-(n:ℝ)) := mul_le_mul_of_nonneg_right hke (Real.exp_pos _).le
    _ = Real.exp (100*p-(n:ℝ)) := by rw [←Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by have H := Nat.le_ceil ((2*a+100)*p); change (2*a+100)*p≤(n:ℝ) at H; linarith)

end ChaosF.Proofs
