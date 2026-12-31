module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxuDc

/-! # Weighted series of symbols satisfy the admissibility and bound predicates -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Finset Metric
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A nonnegative scalar multiple: the derivatives of `w • x` are `w` times those of `x`. -/
lemma mxu_iter_smul {x : Phase → Pos} (hsm : ContDiff ℝ (⊤ : ℕ∞) x) (w : ℝ) (hw : 0 ≤ w)
    (n : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun y => w • x y) z‖ = w * ‖iteratedFDeriv ℝ n x z‖ := by
  have hA : ContDiffAt ℝ n x z := (mxu_cd_nat hsm n).contDiffAt
  show ‖iteratedFDeriv ℝ n (w • x) z‖ = _
  rw [iteratedFDeriv_const_smul_apply (R := ℝ) hA, norm_smul, Real.norm_of_nonneg hw]

/-- Local order-`n` bound of a symbol of bound `MxuBd`, with the bracket replaced by `1 + 2|ρ|`. -/
lemma mxu_bd_loc {T : ℝ} {k : ℕ → ℕ} {C : ℕ → ℝ} {q : ℝ} {x : ℝ → Phase → Pos} {s : ℝ}
    (hq : 0 ≤ q) (hC : ∀ n, 0 ≤ C n) (hs : s ∈ profileTimeInterval T) (hx : MxuBd T k C q x)
    (n : ℕ) (ρ : ℝ) (z : Phase) (hz : ‖z‖ ≤ ρ) :
    ‖iteratedFDeriv ℝ n (x s) z‖ ≤ q * (C n * (1 + 2 * |ρ|) ^ k n) := by
  obtain ⟨-, hxb⟩ := hx
  have h1 := hxb n s hs z
  have hbr : japaneseBracket z ≤ 1 + 2 * |ρ| :=
    (mxu_br_le z).trans (by linarith [le_abs_self ρ])
  have hp : japaneseBracket z ^ k n ≤ (1 + 2 * |ρ|) ^ k n :=
    pow_le_pow_left₀ (mxu_br_nonneg z) hbr _
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (hC n)) hq)

/-- A weighted series of symbols is admissible and satisfies the order-zero bound with the total
weight. -/
theorem mxu_series_adm : MxuSeriesAdm := by
  intro T k C hC q w b hq hb hw hsw
  have hxb : ∀ i n s, s ∈ profileTimeInterval T → ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (b i s) z‖ ≤ q * (C n * japaneseBracket z ^ k n) :=
    fun i n s hs z => (hb i).2.2 n s hs z
  have hout : ∀ s, s ∉ profileTimeInterval T → mxuSer w b s = 0 := by
    intro s hs
    funext z
    have h0 : ∀ i, b i s = 0 := fun i => (hb i).1.2 s hs
    simp [mxuSer, h0]
  -- smoothness and derivatives of a fixed time slice
  have hlocal : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (mxuSer w b s) ∧
      ∀ n z, iteratedFDeriv ℝ n (mxuSer w b s) z =
        ∑' i, iteratedFDeriv ℝ n (fun y => w i • b i s y) z := by
    intro s hs
    have hgs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y => w i • b i s y) := fun i =>
      ContDiff.const_smul (R := ℝ) (w i) ((hb i).1.1.smooth s hs)
    exact mxu_tsum_smooth (g := fun i y => w i • b i s y) (u := w) hsw hw hgs
      (fun n ρ => ⟨q * (C n * (1 + 2 * |ρ|) ^ k n),
        mul_nonneg hq (mul_nonneg (hC n) (by positivity)), fun i x hx => by
          show ‖iteratedFDeriv ℝ n (fun y => w i • b i s y) x‖ ≤ w i * _
          rw [mxu_iter_smul ((hb i).1.1.smooth s hs) (w i) (hw i) n x]
          exact mul_le_mul_of_nonneg_left (mxu_bd_loc hq hC hs (hb i).2 n ρ x hx) (hw i)⟩)
  -- the global order-`n` bound
  have hbd : ∀ n s, s ∈ profileTimeInterval T → ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (mxuSer w b s) z‖ ≤
        (q * ∑' i, w i) * (C n * japaneseBracket z ^ k n) := by
    intro n s hs z
    rw [(hlocal s hs).2 n z]
    have hterm : ∀ i, ‖iteratedFDeriv ℝ n (fun y => w i • b i s y) z‖ ≤
        w i * (q * (C n * japaneseBracket z ^ k n)) := fun i => by
      rw [mxu_iter_smul ((hb i).1.1.smooth s hs) (w i) (hw i) n z]
      exact mul_le_mul_of_nonneg_left (hxb i n s hs z) (hw i)
    have hsn : Summable (fun i => ‖iteratedFDeriv ℝ n (fun y => w i • b i s y) z‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm (hsw.mul_right _)
    calc ‖∑' i, iteratedFDeriv ℝ n (fun y => w i • b i s y) z‖
        ≤ ∑' i, ‖iteratedFDeriv ℝ n (fun y => w i • b i s y) z‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' i, w i * (q * (C n * japaneseBracket z ^ k n)) :=
          Summable.tsum_le_tsum hterm hsn (hsw.mul_right _)
      _ = (q * ∑' i, w i) * (C n * japaneseBracket z ^ k n) := by
          rw [tsum_mul_right]
          ring
  refine ⟨⟨⟨fun s hs => (hlocal s hs).1, ?_, ?_, ?_⟩, hout⟩, hout, fun n s hs z => hbd n s hs z⟩
  · -- joint continuity of the series
    refine mxu_cont_tsum (h := fun i p => w i • b i p.1 p.2) hsw hw (fun i => ?_) (fun ρ => ?_)
    · exact ((hb i).1.1.continuous).const_smul (w i)
    · refine ⟨q * (C 0 * (1 + 2 * |ρ|) ^ k 0), mul_nonneg hq (mul_nonneg (hC 0) (by positivity)),
        fun i p hp hz => ?_⟩
      show ‖w i • b i p.1 p.2‖ ≤ w i * _
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      have h0 := mxu_bd_loc hq hC hp.1 (hb i).2 0 ρ p.2 hz
      rw [norm_iteratedFDeriv_zero] at h0
      exact mul_le_mul_of_nonneg_left h0 (hw i)
  · -- joint continuity of the `n`-th derivative
    intro n hn
    refine ContinuousOn.congr (mxu_cont_tsum (h := fun i p =>
      w i • iteratedFDeriv ℝ n (b i p.1) p.2) hsw hw (fun i => ?_) (fun ρ => ?_)) (fun p hp => ?_)
    · exact ((hb i).1.1.continuous_iteratedFDeriv n hn).const_smul (w i)
    · refine ⟨q * (C n * (1 + 2 * |ρ|) ^ k n), mul_nonneg hq (mul_nonneg (hC n) (by positivity)),
        fun i p hp hz => ?_⟩
      show ‖w i • iteratedFDeriv ℝ n (b i p.1) p.2‖ ≤ w i * _
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (mxu_bd_loc hq hC hp.1 (hb i).2 n ρ p.2 hz) (hw i)
    · show iteratedFDeriv ℝ n (mxuSer w b p.1) p.2 = ∑' i, w i • iteratedFDeriv ℝ n (b i p.1) p.2
      rw [(hlocal p.1 hp.1).2 n p.2]
      refine tsum_congr fun i => ?_
      have hA : ContDiffAt ℝ n (b i p.1) p.2 :=
        (mxu_cd_nat ((hb i).1.1.smooth p.1 hp.1) n).contDiffAt
      exact iteratedFDeriv_const_smul_apply (R := ℝ) hA
  · -- the order-zero bound of the series, in the form required by the smoothness field
    intro n
    exact ⟨k n, (q * ∑' i, w i) * C n, mul_nonneg (mul_nonneg hq (tsum_nonneg hw)) (hC n),
      fun s hs z => by
        rw [mul_assoc]
        exact hbd n s hs z⟩

end RieszChaos.ProofsB.Mxw
