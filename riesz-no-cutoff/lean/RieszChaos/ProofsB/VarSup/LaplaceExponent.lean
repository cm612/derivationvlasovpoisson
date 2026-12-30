module

public import RieszChaos.Infra.SecondChaos

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set
open scoped Topology

/-- The spectral Laplace series remains summable at some exponent greater
than one, with every scaled spectral denominator positive. -/
theorem varSup_laplace_exponent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} (res : HasSpectralResolution A) :
    ∃ p : ℝ, 1 < p ∧ (∀ i, 0 < 1 + p * res.lam i) ∧
      Summable (fun i => p * res.lam i - Real.log (1 + p * res.lam i)) := by
  let J : Set res.ι := {i | 1 / 4 ≤ |res.lam i|}
  have hJ : J.Finite := finite_lam_abs_ge res (by norm_num)
  have hJpos : ∀ᶠ p : ℝ in 𝓝 1, ∀ i ∈ J, 0 < 1 + p * res.lam i := by
    refine hJ.eventually_all.mpr fun i _ => ?_
    have hc : Continuous (fun p : ℝ => 1 + p * res.lam i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt.eventually_const_lt (by simpa using res.one_add_pos i)
  have hlt : ∀ᶠ p : ℝ in 𝓝 1, p < 2 := Iio_mem_nhds (by norm_num)
  have hpnear : ∀ᶠ p : ℝ in 𝓝[>] 1, p < 2 ∧ ∀ i ∈ J, 0 < 1 + p * res.lam i :=
    (hlt.and hJpos).filter_mono nhdsWithin_le_nhds
  have hpgt : ∀ᶠ p : ℝ in 𝓝[>] 1, 1 < p := self_mem_nhdsWithin
  obtain ⟨p, hp, hp₂, hpJ⟩ := (hpgt.and hpnear).exists
  have hp0 : 0 ≤ p := by linarith
  have hsmall {i : res.ι} (hi : i ∉ J) : |p * res.lam i| ≤ 1 / 2 := by
    have hlt : |res.lam i| < 1 / 4 := lt_of_not_ge hi
    rw [abs_mul, abs_of_nonneg hp0]
    calc
      p * |res.lam i| ≤ 2 * |res.lam i| :=
        mul_le_mul_of_nonneg_right hp₂.le (abs_nonneg _)
      _ ≤ 1 / 2 := by linarith
  have hpos (i : res.ι) : 0 < 1 + p * res.lam i := by
    by_cases hi : i ∈ J
    · exact hpJ i hi
    · linarith [(abs_le.mp (hsmall hi)).1]
  refine ⟨p, hp, hpos, ?_⟩
  have hs : Summable fun i => 2 * (p * res.lam i) ^ 2 := by
    simp_rw [mul_pow, ← mul_assoc]
    exact res.summable_sq.mul_left (2 * p ^ 2)
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [hJ.eventually_cofinite_notMem] with i hi
  have hi' : -1 < p * res.lam i := by linarith [hpos i]
  simpa only [Real.norm_eq_abs] using abs_spectralLogTerm_le_two_mul_sq hi' (hsmall hi)

end RieszChaos.ProofsB
