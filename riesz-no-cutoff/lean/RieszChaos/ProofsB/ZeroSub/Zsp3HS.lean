module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegB
public import RieszChaos.ProofsB.ZeroSub.Zsp3L2
public import RieszChaos.ProofsB.ZeroSub.Zsp3Abs

/-! # zsp_3, the hypotheses of the abstract layer for the regularised backward data

For `R > 0`, `N ≥ 1` and a basis `e` of `L²(vlasovMeasure (F N) 0)`, the backward data
`P R hR N hN` satisfies `Zsp3Hyp e T (regularisedPulledBackKernel …) (P …).TR (P …).UR`:
the kernels are dominated by `C F_0(z)^{-1/16}`, so their Hilbert–Schmidt calculus is the
`L²` one of `Zsp3L2`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp3_hyp (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 1 ≤ N) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure (F N) 0))) :
    Zsp3Hyp e T (regularisedPulledBackKernel α χ R (F N) D.Φ) (P R hR N hN).TR
      (P R hR N hN).UR ∧
    (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      inner ℝ (hlJ e (P_R (P R hR N hN).UR s t)) (hlJ e ((P R hR N hN).TR s)) =
        kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
          (regularisedPulledBackKernel α χ R (F N) D.Φ s)) := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have hT : 0 < T := H.hT
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have htr := H.trans N hN
  have hΦ := D.frame.characteristics
  have hFc : ∀ s ∈ profileTimeInterval T, Continuous (F N s) := fun s hs => zsp2r_slice htr hs
  have hFp : ∀ s ∈ profileTimeInterval T, ∀ z, 0 < F N s z := htr.positive
  have hF0c : Continuous (F N 0) := hFc 0 h0
  have hF0p : ∀ z, 0 < F N 0 z := hFp 0 h0
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) 0) := by
    have hZ := H.prob N 0 h0
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  have _hprob := hprob
  obtain ⟨A, hA0, hA'⟩ := H.decay 8
  have hA : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F N s z ≤ A :=
    hA' N hN
  have hsc : ∀ l : ℝ, 0 < l → l < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ z : Phase, ‖velocityScore (F N) s z‖ ≤ C * F N s z ^ (-l) := by
    intro l hl hl'
    obtain ⟨C, hC, h⟩ := H.score l hl hl'
    exact ⟨C, hC, fun s hs => (h N hN s hs).1⟩
  obtain ⟨Cs, hCs0, hCs⟩ := hsc (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨hKc, CK, hCK, hKb⟩ := zsp2r_R1 (χ := χ) hα hT htr hΦ (hb.density N hN) hA0 hA hχ hR
    hCs0 hCs
  -- the weights
  set V : Phase → ℝ := fun z => F N 0 z ^ (-(1 / 16 : ℝ)) with hVd
  have hV0 : ∀ z, 0 ≤ V z := fun z => Real.rpow_nonneg (hF0p z).le _
  have hVm : Measurable V := hF0c.measurable.pow_const _
  have hVV : ∀ z, V z ^ 2 = F N 0 z ^ (-(1 / 8 : ℝ)) := by
    intro z
    simp only [hVd]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hF0p z).le]
    norm_num
  have hfin : ∀ p : ℝ, 0 ≤ p → p < 1 →
      ∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-p)) ∂(vlasovMeasure (F N) 0) < ⊤ := by
    intro p hp hp'
    obtain ⟨c, hc, h⟩ := hb.weight p hp hp'
    exact lt_of_le_of_lt (h N hN 0 h0).1 hc
  have hwi : Integrable (fun z => F N 0 z ^ (-(1 / 8 : ℝ))) (vlasovMeasure (F N) 0) := by
    refine ⟨(hF0c.measurable.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => Real.rpow_nonneg (hF0p z).le _)]
    exact hfin _ (by norm_num) (by norm_num)
  have hVsq : Integrable (fun z => V z ^ 2) (vlasovMeasure (F N) 0) := by
    have e1 : (fun z => V z ^ 2) = fun z => F N 0 z ^ (-(1 / 8 : ℝ)) := funext hVV
    rw [e1]
    exact hwi
  have hVL2 : MemLp V 2 (vlasovMeasure (F N) 0) :=
    (memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).2 hVsq
  -- the backward kernel
  obtain ⟨CP, hCP, hPb'⟩ := hP.2.1 R hR (1 / 32) (by norm_num) (by norm_num)
  have hPb : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z w,
      |(P R hR N hN).P s r z w| ≤ CP * V z * V w := by
    intro s hs r hr z w
    have h := hPb' N hN s hs r hr
    dsimp only at h
    have h' := (h.2.2 z w).2.2
    have e : (-(2 * (1 / 32 : ℝ))) = -(1 / 16 : ℝ) := by norm_num
    rw [e] at h'
    refine le_trans ?_ h'
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hPcont : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
      Continuous fun p : Phase × Phase => (P R hR N hN).P s r p.1 p.2 := fun s hs r hr =>
    (hP.1 R hR N hN).comp_continuous (f := fun p : Phase × Phase => ((s, r), p))
      (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hs, hr⟩, mem_univ _⟩)
  have hKsl : ∀ s ∈ profileTimeInterval T, Continuous fun p : Phase × Phase =>
      regularisedPulledBackKernel α χ R (F N) D.Φ s p.1 p.2 := fun s hs =>
    hKc.comp_continuous (f := fun p : Phase × Phase => (s, p))
      (continuous_const.prodMk continuous_id) (fun p => ⟨hs, mem_univ _⟩)
  -- Hilbert–Schmidt bound of the kernels with the weights `V z`
  have hTc : ContinuousOn (P R hR N hN).TR (profileTimeInterval T) := by
    refine zsp2r_norm_continuousOn (G := fun z => CK * V z) (hVm.const_mul CK) ?_
      (P R hR N hN).prop.represents (fun s hs => (hKsl s hs).measurable)
      (fun s hs z w => hKb s hs z w) (fun z w => ?_)
    · have e : (fun z => ENNReal.ofReal ((2 * (CK * V z)) ^ 2)) =
          fun z => ENNReal.ofReal (4 * CK ^ 2) * ENNReal.ofReal (F N 0 z ^ (-(1 / 8 : ℝ))) := by
        funext z
        rw [← ENNReal.ofReal_mul (by positivity), ← hVV]
        congr 1
        ring
      rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ (by norm_num) (by norm_num)).ne
    · exact hKc.comp (f := fun s : ℝ => (s, (z, w)))
        (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ _⟩)
  -- the square-integrable majorants
  have hGTR : Integrable (fun p : Phase × Phase => (CK * V p.1) ^ 2)
      ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) := by
    have hone : Integrable (fun _ : Phase => (1 : ℝ)) (vlasovMeasure (F N) 0) :=
      integrable_const 1
    have h1 := (hVsq.const_mul (CK ^ 2)).mul_prod hone
    refine h1.congr (Eventually.of_forall fun p => ?_)
    ring
  have hGP : Integrable (fun p : Phase × Phase => (CP * (V p.1 * V p.2)) ^ 2)
      ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) := by
    have h1 := (hVsq.const_mul (CP ^ 2)).mul_prod hVsq
    refine h1.congr (Eventually.of_forall fun p => ?_)
    ring
  -- sections of the generator kernel
  have hKsec : ∀ s ∈ profileTimeInterval T, ∀ z,
      MemLp (fun w => regularisedPulledBackKernel α χ R (F N) D.Φ s z w) 2
        (vlasovMeasure (F N) 0) := by
    intro s hs z
    have hm : Measurable (fun w => regularisedPulledBackKernel α χ R (F N) D.Φ s z w) :=
      ((hKsl s hs).comp (continuous_const.prodMk continuous_id)).measurable
    refine MemLp.of_bound (μ := vlasovMeasure (F N) 0) hm.aestronglyMeasurable (CK * V z)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact hKb s hs z w
  -- the generator: Hilbert–Schmidt and continuity of `s ↦ J(T_s)`
  have hsTR : ∀ s ∈ profileTimeInterval T, IsHilbertSchmidt ((P R hR N hN).TR s) := fun s hs =>
    zsp3_isHS (k := regularisedPulledBackKernel α χ R (F N) D.Φ s)
      (hkm := (hKsl s hs).measurable) (G := fun p => CK * V p.1) hGTR
      (fun p => hKb s hs p.1 p.2) ((P R hR N hN).prop.represents s hs)
  have hKcont : ∀ z w, ContinuousOn (fun s => regularisedPulledBackKernel α χ R (F N) D.Φ s z w)
      (profileTimeInterval T) := fun z w =>
    hKc.comp (f := fun s : ℝ => (s, (z, w)))
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ _⟩)
  have hjTR : ContinuousOn (fun s => hlJ e ((P R hR N hN).TR s)) (profileTimeInterval T) :=
    zsp3_hlJ_continuousOn e (kk := fun s => regularisedPulledBackKernel α χ R (F N) D.Φ s)
      (Top := fun s => (P R hR N hN).TR s) (G := fun p => CK * V p.1) hGTR
      (fun s hs => (hKsl s hs).measurable) (fun s hs p => hKb s hs p.1 p.2)
      (fun s hs z => hKsec s hs z) (fun s hs => (P R hR N hN).prop.represents s hs) hKcont
  -- the kernel `P_{s,t}`: Hilbert–Schmidt and continuity in the terminal time
  have hPsl : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      Measurable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2) := fun s hs t ht =>
    (hPcont s hs t ht).measurable
  have hsP : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidt (P_R (P R hR N hN).UR s t) := fun s hs t ht =>
    zsp3_isHS (k := (P R hR N hN).P s t) (hkm := hPsl s hs t ht)
      (G := fun p => CP * (V p.1 * V p.2)) hGP (fun p => by
        have := hPb s hs t ht p.1 p.2
        rwa [mul_assoc] at this) ((P R hR N hN).represents s hs t ht)
  -- the section `w ↦ P_{0,t}(z,w)` is square integrable
  have hPsec : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z,
      MemLp (fun w => (P R hR N hN).P s t z w) 2 (vlasovMeasure (F N) 0) := by
    intro s hs t ht z
    refine MemLp.mono' (hVL2.const_mul (CP * V z)) ?_ (ae_of_all _ fun w => ?_)
    · exact ((hPcont s hs t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hPb s hs t ht z w
  have hPt0 : ∀ z w, ContinuousOn (fun t => (P R hR N hN).P 0 t z w) (profileTimeInterval T) :=
    fun z w => (hP.1 R hR N hN).comp (f := fun t : ℝ => ((0, t), (z, w)))
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun t ht => ⟨⟨h0, ht⟩, mem_univ _⟩)
  have hjP0 : ContinuousOn (fun t => hlJ e (P_R (P R hR N hN).UR 0 t))
      (profileTimeInterval T) :=
    zsp3_hlJ_continuousOn e (kk := fun t z w => (P R hR N hN).P 0 t z w)
      (Top := fun t => P_R (P R hR N hN).UR 0 t) (G := fun p => CP * (V p.1 * V p.2)) hGP
      (fun t ht => (hPcont 0 h0 t ht).measurable)
      (fun t ht p => by
        have := hPb 0 h0 t ht p.1 p.2
        rwa [mul_assoc] at this)
      (fun t ht z => hPsec 0 h0 t ht z) (fun t ht => (P R hR N hN).represents 0 h0 t ht) hPt0
  -- the pairing identity of the trace-log derivative
  have hpair : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      inner ℝ (hlJ e (P_R (P R hR N hN).UR s t)) (hlJ e ((P R hR N hN).TR s)) =
        kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
          (regularisedPulledBackKernel α χ R (F N) D.Φ s) := by
    intro s hs t ht
    unfold kernelPairing
    exact zsp3_inner e (k := (P R hR N hN).P s t)
      (l := regularisedPulledBackKernel α χ R (F N) D.Φ s)
      (G := fun p => CP * (V p.1 * V p.2)) (H := fun p => CK * V p.1)
      (hPsl s hs t ht) hGP (fun p => by
        have := hPb s hs t ht p.1 p.2
        rwa [mul_assoc] at this) (fun z => hPsec s hs t ht z)
      (hKsl s hs).measurable hGTR (fun p => hKb s hs p.1 p.2) (fun z => hKsec s hs z)
      ((P R hR N hN).represents s hs t ht) ((P R hR N hN).prop.represents s hs)
  exact ⟨{ prop := (P R hR N hN).prop
           cont := hTc
           hsTR := hsTR
           jTR := hjTR
           hsP := hsP
           jP0 := hjP0 }, hpair⟩

end RieszChaos.ProofsB
