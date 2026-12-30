module

public import RieszChaos.ProofsB.VarSup.ProcessVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB

/-- A continuous path with a first-moment increment bound has a measurable
envelope controlled by the initial value and the total increment budget. -/
theorem varSup_process_envelope {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : ℝ → Ω → ℝ)
    (hm : ∀ t ∈ Icc (0 : ℝ) T, Measurable (x t))
    (hc : ∀ z, ContinuousOn (fun t => x t z) (Icc 0 T))
    {K L : ℝ} (hL : 0 ≤ L)
    (h0 : (∫⁻ z, ENNReal.ofReal |x 0 z| ∂μ) ≤ ENNReal.ofReal K)
    (hi : ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T,
      (∫⁻ z, ENNReal.ofReal |x u z - x v z| ∂μ) ≤ ENNReal.ofReal (L * dist u v)) :
    ∃ e : Ω → ℝ≥0∞, Measurable e ∧
      (∫⁻ z, e z ∂μ) ≤ ENNReal.ofReal K + ENNReal.ofReal (L * T) ∧
      ∀ z t, t ∈ Icc (0 : ℝ) T → ENNReal.ofReal |x t z| ≤ e z := by
  let f (n i : ℕ) (z : Ω) := x (varSupProcessTimeMesh hT n i) z
  let a (z : Ω) := ENNReal.ofReal |x 0 z|
  let b (n i : ℕ) (z : Ω) := ENNReal.ofReal |f n (i + 1) z - f n i z|
  let C (n : ℕ) (z : Ω) := a z + ∑ i ∈ Finset.range n, b n i z
  have hma : Measurable a := (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp
    (hm 0 ⟨le_rfl, hT.le⟩)
  have hmb (n i : ℕ) : Measurable (b n i) :=
    (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp
      ((hm _ (varSupProcessTimeMesh hT n (i + 1)).property).sub (hm _ (varSupProcessTimeMesh hT n i).property))
  have hmC (n : ℕ) : Measurable (C n) :=
    hma.add (Finset.measurable_sum _ fun i _ => hmb n i)
  have hC (n : ℕ) : (∫⁻ z, C n z ∂μ) ≤ ENNReal.ofReal K + ENNReal.ofReal (L * T) := by
    rw [show C n = fun z => a z + ∑ i ∈ Finset.range n, b n i z from rfl,
      lintegral_add_left hma, lintegral_finsetSum _ (fun i _ => hmb n i)]
    apply add_le_add h0
    by_cases hn : 0 < n
    · calc
        _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (L * (T / (n : ℝ))) := by
          refine Finset.sum_le_sum fun i hi' => ?_
          have hb := hi _ (varSupProcessTimeMesh hT n (i + 1)).property _ (varSupProcessTimeMesh hT n i).property
          change (∫⁻ z, b n i z ∂μ) ≤
            ENNReal.ofReal (L * dist (varSupProcessTimeMesh hT n (i + 1)) (varSupProcessTimeMesh hT n i)) at hb
          rwa [varSup_mesh_step hT n i hn (Finset.mem_range.mp hi')] at hb
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    · simp [Nat.eq_zero_of_not_pos hn]
  let e (z : Ω) := liminf (fun n => C n z) atTop
  refine ⟨e, Measurable.liminf hmC, ?_, ?_⟩
  · refine (lintegral_liminf_le hmC).trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro w hw
    obtain ⟨n, hn⟩ := hw.exists
    exact hn.trans (hC n)
  let idx (t : Icc (0 : ℝ) T) (n : ℕ) := ⌊(n : ℝ) * (t : ℝ) / T⌋₊
  have hidx (t : Icc (0 : ℝ) T) (n : ℕ) : idx t n ≤ n :=
    Nat.floor_le_of_le ((div_le_iff₀ hT).mpr
      (mul_le_mul_of_nonneg_left t.property.2 (by positivity)))
  have hleft (t : Icc (0 : ℝ) T) (n : ℕ) (hn : 0 < n) :
      (idx t n : ℝ) * T / (n : ℝ) ≤ (t : ℝ) := by
    have hl : (idx t n : ℝ) ≤ (n : ℝ) * (t : ℝ) / T :=
      Nat.floor_le (div_nonneg (mul_nonneg (by positivity) t.property.1) hT.le)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (by rw [mul_comm (t : ℝ)]; exact (le_div_iff₀ hT).mp hl)
  have hmesh (t : Icc (0 : ℝ) T) :
      Tendsto (fun n => varSupProcessTimeMesh hT n (idx t n)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat T)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) * (t : ℝ) / T < (idx t n : ℝ) + 1 := Nat.lt_floor_add_one _
    change dist (min T ((idx t n : ℝ) * T / (n : ℝ))) (t : ℝ) ≤ _
    rw [min_eq_right ((hleft t n hn).trans t.property.2), Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (hleft t n hn))]
    refine (le_div_iff₀ hn').mpr ?_
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [(div_lt_iff₀ hT).mp hlt]
  intro z t ht
  let u : Icc (0 : ℝ) T := ⟨t, ht⟩
  have hx : Continuous (fun v : Icc (0 : ℝ) T => x v z) := continuousOn_iff_continuous_domRestrict.mp (hc z)
  have htlim : Tendsto (fun n => ENNReal.ofReal |f n (idx u n) z|) atTop
      (𝓝 (ENNReal.ofReal |x t z|)) :=
    ((ENNReal.continuous_ofReal.comp continuous_abs).comp hx).continuousAt.tendsto.comp (hmesh u)
  change ENNReal.ofReal |x t z| ≤ liminf (fun n => C n z) atTop
  rw [← htlim.liminf_eq]
  refine liminf_le_liminf ?_
    (hu := isCoboundedUnder_ge_of_le atTop (f := fun n => C n z) (x := (⊤ : ℝ≥0∞)) (fun _ => le_top))
    (hv := ⟨0, Eventually.of_forall (fun _ => zero_le)⟩)
  apply Eventually.of_forall
  intro n
  have hzero : f n 0 z = x 0 z := by simp [f, varSupProcessTimeMesh, hT.le]
  have htelescope : (∑ i ∈ Finset.range (idx u n), (f n (i + 1) z - f n i z)) =
      f n (idx u n) z - x 0 z := by
    rw [Finset.sum_range_sub (fun i => f n i z), hzero]
  have hbound : |f n (idx u n) z| ≤ |x 0 z| +
      ∑ i ∈ Finset.range (idx u n), |f n (i + 1) z - f n i z| := by
    calc
      _ = |x 0 z + (f n (idx u n) z - x 0 z)| := by congr 1; ring
      _ ≤ |x 0 z| + |f n (idx u n) z - x 0 z| := abs_add_le _ _
      _ ≤ _ := by rw [← htelescope]; exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hidx u n))
    (fun _ _ _ => zero_le))

end RieszChaos.ProofsB
