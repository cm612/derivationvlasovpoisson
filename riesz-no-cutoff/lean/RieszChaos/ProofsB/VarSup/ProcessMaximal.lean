module

public import RieszChaos.ProofsB.VarSup.ProcessPeak
public import RieszChaos.ProofsB.VarSup.ProcessPeakMass
public import RieszChaos.ProofsB.VarSup.ProcessSample

/-! # Maximal estimate for corrected endpoint errors (TeX 605–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- A first moment envelope at each time controls the probability of
any large endpoint error before the first crossing of the barrier. -/
theorem varSup_process_maximal (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) {n : ℕ} (A : VarSupSweep T n) (M : ℝ)
    {ε : ℝ} (he : 0 < ε)
    (hc : ∀ z, IsCollisionFree z →
      Continuous fun t : processTimeInterval T => A.F t t z - A.F t 0 z)
    {K : ℝ≥0∞}
    (hb : ∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
      (∫⁻ y, e y ∂productLaw f s n) ≤ K ∧
      ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
        ENNReal.ofReal |A.G t s z| ≤ e (P.S n s z)) :
    initialProductLaw (f 0) n
      {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧ ε < |A.F t t z - A.F t 0 z|} ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * K) / ENNReal.ofReal ε := by
  obtain ⟨B,hB,hcomp,hpeak⟩ := varSup_sweep_peak hf.hT A
    (varSup_process_measurable P hx n) M hc
  refine le_trans ?_ (varSup_process_peak_mass hf (P.hS n) B hB he (M := M) (C := K) ?_)
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
    have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
    have hfree : ∀ᵐ z ∂initialProductLaw (f 0) n, IsCollisionFree z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      exact fun z hz => Classical.byContradiction fun h =>
        hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
    apply measure_mono_ae
    filter_upwards [hfree] with z hz
    rintro ⟨t,ht,ht'⟩
    exact hpeak z hz t ht ε he ht'
  intro s hs
  obtain ⟨e,he',hE⟩ := hb s hs
  refine ⟨e,he',?_⟩
  intro z hz
  apply hcomp s hs z hz
  intro hM t ht
  rw [(hx n z).1 hz] at hM
  change pathLogRatio (P.S n) f (f 0) s z ≤ M at hM
  refine (hE z hz t ht).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos M).le,← Real.exp_add]
  exact le_mul_of_one_le_left' (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith)))

end RieszChaos.ProofsB
