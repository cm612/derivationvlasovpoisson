module

public import RieszChaos.ProofsB.ZeroSub.ZstFlow
public import RieszChaos.ProofsB.VarSup.ProcessPeakMass
public import RieszChaos.ProofsB.VarSup.ProcessMaximal

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

/-- A measurable observable bounded along the flow can be estimated under
the endpoint product law, even when its majorant is not measurable. -/
theorem zst_process_level {α T : ℝ} {f : ℝ → Phase → ℝ}
    {n : ℕ} (hf : ZsbRow T f n) {S : ℝ → Config n → Config n}
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g e : Config n → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ z, IsCollisionFree z → g z ≤ e (S s z)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)) * g z
      ∂initialProductLaw (f 0) n) ≤ ∫⁻ y, e y ∂productLaw f s n := by
  let μ := initialProductLaw (f 0) n
  let w (z : Config n) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z))
  let G := μ.withDensity w
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (zst_projection_log hf hS hs).neg)
  have hfree (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      ∀ᵐ z ∂initialProductLaw (f r) n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
      (hf.meas r hr))
    intro z hz
    by_contra hzc
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hzc)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hGfree : ∀ᵐ z ∂G, IsCollisionFree z :=
    (withDensity_absolutelyContinuous μ w).ae_le (hfree 0 h0)
  have hpush : G.map (S s) = productLaw f s n := zsb_likelihood_law hf hS hs
  calc
    _ = ∫⁻ z, g z ∂G := (lintegral_withDensity_eq_lintegral_mul μ hw hg).symm
    _ = ∫⁻ z, g (S (-s) (S s z)) ∂G := by
      apply lintegral_congr_ae
      filter_upwards [hGfree] with z hz
      rw [← hS.flow_add (-s) s z hz, neg_add_cancel, hS.zero]
    _ = ∫⁻ y, g (S (-s) y) ∂productLaw f s n := by
      rw [← hpush]
      exact (lintegral_map (f := fun y => g (S (-s) y))
        (hg.comp (hS.measurable (-s))) (hS.measurable s)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      have hy : ∀ᵐ y ∂productLaw f s n, IsCollisionFree y := hfree s hs
      filter_upwards [hy] with y hy
      have hb := h (S (-s) y) (hS.preserves_collisionFree (-s) y hy)
      rwa [← hS.flow_add s (-s) y hy, add_neg_cancel, hS.zero] at hb

/-- A jointly measurable envelope dominated by weighted endpoint majorants
has a uniform tail bound for its time integral. -/
theorem zst_process_peak_mass {α T : ℝ} {f : ℝ → Phase → ℝ}
    {n : ℕ} (hf : ZsbRow T f n) {S : ℝ → Config n → Config n}
    (hS : IsRieszParticleFlow α S) (B : ℝ → Config n → ℝ≥0∞)
    (hm : Measurable (Function.uncurry B)) {M ε : ℝ} (he : 0 < ε)
    {C : ℝ≥0∞} (hb : ∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
      (∫⁻ y, e y ∂productLaw f s n) ≤ C ∧ ∀ z, IsCollisionFree z →
        B s z ≤ ENNReal.ofReal (Real.exp M) *
          (ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)) * e (S s z))) :
    initialProductLaw (f 0) n {z | ENNReal.ofReal ε ≤ ∫⁻ s in Ioo (0 : ℝ) T, B s z} ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * C) / ENNReal.ofReal ε := by
  let μ := initialProductLaw (f 0) n
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let _ : IsProbabilityMeasure μ := hf.initial
  let A := ENNReal.ofReal (Real.exp M)
  have hA : A ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos M))
  have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hlevel (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : (∫⁻ z, B s z ∂μ) ≤ A * C := by
    obtain ⟨e, heC, hdom⟩ := hb s hs
    have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
    let w (z : Config n) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z))
    let g (z : Config n) := (A * w z)⁻¹ * B s z
    have hw : Measurable w := ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (zst_projection_log hf hS hs').neg)
    have hg : Measurable g := (measurable_const.mul hw).inv.mul hm.of_uncurry_left
    have hw₀ (z : Config n) : w z ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hwtop (z : Config n) : w z ≠ ∞ := ENNReal.ofReal_ne_top
    have hg_le (z : Config n) (hz : IsCollisionFree z) : g z ≤ e (S s z) := by
      have hcancel := ENNReal.inv_mul_cancel (mul_ne_zero hA (hw₀ z))
        (ENNReal.mul_ne_top hAtop (hwtop z))
      calc
        g z ≤ (A * w z)⁻¹ * (A * (w z * e (S s z))) :=
          mul_le_mul' le_rfl (hdom z hz)
        _ = e (S s z) := by rw [← mul_assoc A, ← mul_assoc, hcancel, one_mul]
    have hweighted : (∫⁻ z, w z * g z ∂μ) ≤ C :=
      (zst_process_level hf hS hs' hg hg_le).trans heC
    calc
      (∫⁻ z, B s z ∂μ) = ∫⁻ z, A * (w z * g z) ∂μ := by
        apply lintegral_congr
        intro z
        rw [← mul_assoc, show g z = (A * w z)⁻¹ * B s z from rfl, ← mul_assoc,
          ENNReal.mul_inv_cancel (mul_ne_zero hA (hw₀ z)) (ENNReal.mul_ne_top hAtop (hwtop z)),
          one_mul]
      _ ≤ A * C := by
        have hmg : Measurable (fun z => w z * g z) := hw.mul hg
        rw [lintegral_const_mul A hmg]
        exact mul_le_mul' le_rfl hweighted
  have htotal : (∫⁻ z, ∫⁻ s, B s z ∂ν ∂μ) ≤ ENNReal.ofReal T * (A * C) := by
    rw [← lintegral_lintegral_swap (μ := ν) (ν := μ) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) T, A * C ∂volume :=
        setLIntegral_mono' measurableSet_Ioo hlevel
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
  exact (meas_ge_le_lintegral_div (hm.lintegral_prod_left (μ := ν)).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr he)) ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right htotal _)

/-- A first-moment envelope bounds the field error before likelihood crossing. -/
theorem zst_process_maximal {α T : ℝ} {f : ℝ → Phase → ℝ} {m n : ℕ}
    (hf : ZsbRow T f n) {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {X : Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : Measurable X)
    (hlog : ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
      (X z t).2 = pathLogRatio S f (f 0) t z)
    (A : VarSupSweep T n) (M : ℝ)
    {ε : ℝ} (he : 0 < ε)
    (hc : ∀ z, IsCollisionFree z →
      Continuous fun t : processTimeInterval T => A.F t t z - A.F t 0 z)
    {K : ℝ≥0∞}
    (hb : ∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
      (∫⁻ y, e y ∂productLaw f s n) ≤ K ∧
      ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
        ENNReal.ofReal |A.G t s z| ≤ e (S s z)) :
    initialProductLaw (f 0) n
      {z | ∃ t, VarSupPrefix Prod.snd M (X z) t ∧ ε < |A.F t t z - A.F t 0 z|} ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * K) / ENNReal.ofReal ε := by
  obtain ⟨B,hB,hcomp,hpeak⟩ := varSup_sweep_peak hf.hT A
    hx M hc
  refine le_trans ?_ (zst_process_peak_mass hf hS B hB he (M := M) (C := K) ?_)
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
    have hfin := hf.meas 0 h0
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
  rw [hlog z hz] at hM
  change pathLogRatio (S) f (f 0) s z ≤ M at hM
  refine (hE z hz t ht).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos M).le,← Real.exp_add]
  exact le_mul_of_one_le_left' (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith)))


#print axioms zst_process_level
#print axioms zst_process_peak_mass
#print axioms zst_process_maximal

end RieszChaos.ProofsB
