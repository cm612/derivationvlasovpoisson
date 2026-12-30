module

public import RieszChaos.ProofsB.VarSup.ProcessLevel

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A jointly measurable envelope dominated by weighted endpoint majorants
has a uniform tail bound for its time integral. -/
theorem varSup_process_peak_mass {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {n : ℕ} {S : ℝ → Config n → Config n}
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
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_initialProductLaw_of_base hf n
  let A := ENNReal.ofReal (Real.exp M)
  have hA : A ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos M))
  have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hlevel (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : (∫⁻ z, B s z ∂μ) ≤ A * C := by
    obtain ⟨e, heC, hdom⟩ := hb s hs
    have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
    let w (z : Config n) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z))
    let g (z : Config n) := (A * w z)⁻¹ * B s z
    have hw : Measurable w := ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (varSup_projection_log hf hS hs').neg)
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
      (varSup_process_level hf hS hs' hg hg_le).trans heC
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

end RieszChaos.ProofsB
