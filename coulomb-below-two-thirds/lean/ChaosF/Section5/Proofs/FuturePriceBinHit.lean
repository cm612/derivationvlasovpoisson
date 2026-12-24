module
public import ChaosF.Section5.Proofs.FuturePriceMin

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

/-- A price bin supplies a genuine bounded phase-box encounter on the
past of the endpoint array, regardless of the direction of the step. -/
theorem future_price_bin_hit {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hsmall₁ : Cf*I.h≤1/16) (hsmall₂ : Cf*I.h^2≤1/16)
    (back : Bool) (x y : Phase) (R U : ℝ)
    (hR : I.pr E back x y≤R) (hU : I.pu E back x y≤U) :
    ∃ a∈Icc 0 I.h, ‖(ref E.φ I.b (-a) (I.path E back I.b x)).1-
       (ref E.φ I.b (-a) (I.path E back I.b y)).1‖≤R ∧
      ‖(ref E.φ I.b (-a) (I.path E back I.b x)).2-
       (ref E.φ I.b (-a) (I.path E back I.b y)).2‖≤2*U := by
  obtain ⟨_,_,_,a,ha,hx,hv⟩ := future_price_hit hE hN I hI hh hh1 hsmall₁ hsmall₂ back x y
  exact ⟨a,ha,hx.trans hR,hv.trans (mul_le_mul_of_nonneg_left hU (by norm_num))⟩

/-- The measurable one-visit test at the step endpoint covers every
actual past price bin with y≤2 h u. Constants in the speed cap are
enlarged, rather than changing the frozen prices. -/
theorem future_price_bin_test {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hsmall₁ : Cf*I.h≤1/16) (hsmall₂ : Cf*I.h^2≤1/16)
    (hsmall₃ : max 1 Cf*(2*I.h)≤1/21)
    (hW : ∀ t∈Icc (-(2*I.h)) (2*I.h),I.b+t∈paddedWindow E.T pad)
    (back : Bool) (x y : Phase) (R U : ℝ)
    (hR : 0<R) (hU : 0<U) (hRU : R≤2*I.h*U)
    (hpr : I.pr E back x y≤R) (hpu : I.pu E back x y≤U) :
    futureOneKernel E I.b (2*I.h) R (2*U) true true (I.path E back I.b x) (I.path E back I.b y)=1 := by
  obtain ⟨a,ha,hx,hv⟩ := future_price_bin_hit hE hN I hI hh hh1 hsmall₁ hsmall₂ back x y R U hpr hpu
  have hbW : I.b∈paddedWindow E.T pad := by
    have hh := hW 0 ⟨by linarith,by linarith⟩
    simpa only [add_zero] using hh
  have hR2 : R≤2*U := by nlinarith [mul_le_mul_of_nonneg_right hh1 hU.le]
  have hroom : a+R/(4*(2*U))≤2*I.h := by
    have hh' : R/(4*(2*U))≤I.h := (div_le_iff₀ (by positivity : 0<4*(2*U))).mpr (by nlinarith [hRU,mul_nonneg hh.le hU.le])
    linarith [ha.2]
  exact future_one_hit hE hbW (by positivity) hW hsmall₃ hR (by positivity) hR2 ha.1 hroom true true _ _
    (by simpa using hx) (by simpa using hv)
end ChaosF.Proofs
