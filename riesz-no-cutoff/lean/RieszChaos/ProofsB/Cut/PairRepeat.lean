module

public import RieszChaos.ProofsB.Cut.PairRows
public import RieszChaos.ProofsB.S11Aux

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

theorem cut_pair_repeat (D : CutTrial) (n N : ℕ) (s : ℝ) (hn : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (w : ℝ → ℝ) (hw : Measurable w) (hw' : ∀ t, |w t| ≤ 1)
    (i j : Fin N) (hij : i < j) {B : ℝ}
    (he : let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
          Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B) :
    let p := cut_pair_term D n N s w i j
    MemLp p 2 (productLaw (D.F N) s N) ∧
      (∫ Z, (p Z)^2 ∂productLaw (D.F N) s N) ≤ B := by
  let p := cut_pair_term D n N s w i j
  let μ := productLaw (D.F N) s N
  let L := cut_raw D n N s i j
  let h := signH D.row N
  have hh : 0 ≤ h := (lengthScale_pos _ hn).le
  have ha := cut_triple_symbol_continuous D N hn
  have hm : Measurable (fun q : Config N × ℝ => w q.2 * L q.2 q.1) :=
    (hw.comp measurable_snd).mul (cut_triple_raw_measurable D n N s hn ha.measurable i j)
  have hp : Measurable p :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable
  let X := fun Z => (∫ u in (0:ℝ)..h, |L u Z|)^2
  have hb (Z : Config N) : p Z ^ 2 ≤ X Z := by
    have hc := (cut_triple_raw_continuousOn D n N hn s hs i j hij.ne Z ha).abs
    have hi : IntervalIntegrable (fun t => |L t Z|) volume 0 h :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hh] using hc)
    have hle : |p Z| ≤ ∫ t in Ioc 0 h, |L t Z| := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (S11.integral_le_of_pointwise_le (fun t => ?_) (fun t => abs_nonneg _) hi.1)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw' _)
    unfold X
    rw [intervalIntegral.integral_of_le hh, ← sq_abs (p Z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle _
  have hi : Integrable (fun Z => p Z ^ 2) μ := by
    refine he.1.mono' (hp.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb Z
  exact ⟨(memLp_two_iff_integrable_sq hp.aestronglyMeasurable).2 hi,
    (integral_mono hi he.1 hb).trans he.2⟩

end RieszChaos.ProofsB
