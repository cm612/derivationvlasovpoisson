module

public import RieszChaos.ProofsB.ZeroSub.Zsp5Op
public import RieszChaos.ProofsB.ZeroSub.Zsp5Abs
public import RieszChaos.ProofsB.VarSup.ProcessPairEnvelope

/-! # zsp_5: centring, `L²` increments and the pair envelope -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- L5 from the centring of `T^R - T`, and the continuity, measurability and absolute convergence
of the compositions. -/
theorem zsp5_main (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) (hz : ZspBack D P)
    (hl : ZspPLip D P)
    (hcent : ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T,
      IsSeparatelyCentred (vlasovMeasure (F N) s) (zsp5Q α χ R (F N) s))
    (hcont : ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T,
      ∀ z z' : Phase, ContinuousOn (fun t => zspQuad D P R hR N hN s t z z')
        (profileTimeInterval T))
    (hmeas : ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, Measurable (Function.uncurry (zspQuad D P R hR N hN s t)))
    (hint : ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        Integrable (fun w => zspPhys D P R hR N hN s t z w * zsp5Q α χ R (F N) s w z')
          (vlasovMeasure (F N) s) ∧
        Integrable (fun w => zsp5Q α χ R (F N) s w z * zspPhys D P R hR N hN s t w z')
          (vlasovMeasure (F N) s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N,
      ∀ s ∈ processTimeInterval T, ∃ e : Config N → ℝ≥0∞, Measurable e ∧
        (∫⁻ z, e z ∂productLaw (F N) s N) ≤ ENNReal.ofReal (C * R ^ (2 - α)) ∧
        ∀ z, ∀ t ∈ Icc s T,
          ENNReal.ofReal |pairKernelAverage (zspQuad D P R hR N hN s t) z| ≤ e z := by
  have hT : 0 < T := H.hT
  obtain ⟨B, E, hB, hE, hop⟩ := zsp5_op hα1 hα2 H hχ
  obtain ⟨Cl, hCl, hlip⟩ := hl
  obtain ⟨CP, hCP, hPb⟩ : ∃ CP : ℝ → ℝ, (∀ R, 0 ≤ CP R) ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ z w : Phase, |(P R hR N hN).P s t z w| ≤
        CP R * F N 0 z ^ (-(1 / 8 : ℝ)) * F N 0 w ^ (-(1 / 8 : ℝ)) := by
    have h : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ hR : 0 < R, ∀ N : ℕ, ∀ hN : 1 ≤ N,
        ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z w : Phase,
          |(P R hR N hN).P s t z w| ≤
            C * F N 0 z ^ (-(1 / 8 : ℝ)) * F N 0 w ^ (-(1 / 8 : ℝ)) := by
      intro R
      by_cases hR : 0 < R
      · obtain ⟨C, hC0, hC⟩ := hP.2.1 R hR (1 / 16) (by norm_num) (by norm_num)
        refine ⟨C, hC0, fun _ N hN s hs t ht z w => ?_⟩
        have h := hC N hN s hs t ht
        dsimp only at h
        have h' := (h.2.2 z w).2.2
        rw [show -(2 * (1 / 16 : ℝ)) = -(1 / 8 : ℝ) by norm_num] at h'
        have n1 := norm_nonneg (fderiv ℝ (Function.uncurry ((P R hR N hN).P s t)) (z, w))
        have n2 := abs_nonneg
          (derivWithin (fun u => (P R hR N hN).P s u z w) (profileTimeInterval T) t)
        have n3 := norm_nonneg (fderiv ℝ (fun p : Phase × Phase => derivWithin
          (fun u => (P R hR N hN).P s u p.1 p.2) (profileTimeInterval T) t) (z, w))
        linarith
      · exact ⟨0, le_rfl, fun h => absurd h hR⟩
    choose C hC0 hC using h
    exact ⟨C, hC0, fun R hR => hC R hR⟩
  have hsub : Icc (0 : ℝ) T ⊆ profileTimeInterval T := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  refine ⟨4 * B * Cl * T, by positivity, fun R hR hR1 N hN s hsT => ?_⟩
  have hsI : s ∈ Icc (0 : ℝ) T := hsT
  have hs : s ∈ profileTimeInterval T := hsub hsI
  have hZ := H.prob N s hs
  haveI hμ : IsProbabilityMeasure (vlasovMeasure (F N) s) := by
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  obtain ⟨hQm, _, hQS, hQop⟩ := hop N hN s hs R hR hR1
  have hΦ : ContDiff ℝ 1 (D.Φ 0 s) := by
    obtain ⟨M, _, hM⟩ := hb.deriv
    exact (hM s hs).1
  have hdens : ∀ x, F N 0 (D.Φ 0 s x) = F N s x := fun x => (hb.density N hN s hs x).symm
  have htr := H.trans N hN
  have hFpos : ∀ z, 0 < F N s z := htr.positive s hs
  have hFm : Measurable (F N s) := H.meas N s hs
  -- the weight
  set μ := vlasovMeasure (F N) s with hμdef
  set w8 : Phase → ℝ := fun z => F N s z ^ (-(1 / 8 : ℝ)) with hw8
  have hw8m : Measurable w8 := hFm.pow_const _
  have hw80 : ∀ z, 0 ≤ w8 z := fun z => Real.rpow_nonneg (hFpos z).le _
  have hw8i : Integrable w8 μ := by
    obtain ⟨c, hc, h⟩ := hb.weight (1 / 8) (by norm_num) (by norm_num)
    refine ⟨hw8m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw80)]
    exact lt_of_le_of_lt (h N hN s hs).1 hc
  -- finiteness for the pointwise integrals
  have hfin : ∀ y : Phase, ∫⁻ w, (bkBall α (2 * R) (position w - position y) + 1) *
      ENNReal.ofReal (w8 w) ^ 2 ∂μ ≠ ⊤ := by
    intro y
    obtain ⟨c, hc, h⟩ := hb.weight (1 / 4) (by norm_num) (by norm_num)
    obtain ⟨hw1, hw2⟩ := h N hN s hs
    have hsq : ∀ w, ENNReal.ofReal (w8 w) ^ 2 = ENNReal.ofReal (F N s w ^ (-(1 / 4 : ℝ))) := by
      intro w
      rw [← ENNReal.ofReal_pow (hw80 w), hw8]
      congr 1
      dsimp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hFpos w).le]
      norm_num
    have hg : Measurable fun u : Pos => bkBall α (2 * R) (u - position y) :=
      (bkBall_measurable α (2 * R)).comp (measurable_id.sub measurable_const)
    have hball : ∫⁻ w, ENNReal.ofReal (F N s w ^ (-(1 / 4 : ℝ))) *
        bkBall α (2 * R) (position w - position y) ∂μ ≠ ⊤ := by
      have h3 := hw2 (fun u => bkBall α (2 * R) (-u - position y))
        (hg.comp measurable_neg) 0
      simp only [zero_sub, neg_neg] at h3
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc.ne ?_) h3
      have hα : IsRieszExponent α :=
        ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
      have hI : ∫⁻ u, bkBall α (2 * R) (u - position y) ≠ ⊤ := by
        rw [lintegral_sub_right_eq_self (μ := (volume : Measure Pos)) (bkBall α (2 * R))
          (position y)]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (bk_ball_integral_lt_top hα).ne) (zsp5_ball hα (by linarith))
      exact ne_top_of_le_ne_top hI (lintegral_mono fun u =>
        mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (bkA_le_one u)))
    simp only [hsq, add_mul, one_mul]
    have hm1 : Measurable fun w : Phase => ENNReal.ofReal (F N s w ^ (-(1 / 4 : ℝ))) :=
      (hFm.pow_const _).ennreal_ofReal
    rw [lintegral_add_right _ hm1]
    refine ENNReal.add_ne_top.2 ⟨?_, ne_top_of_le_ne_top hc.ne hw1⟩
    simpa only [mul_comm] using hball
  have hQw : ∀ y : Phase, Integrable (fun w => zsp5Q α χ R (F N) s w y * w8 w) μ := by
    intro y
    refine ⟨((hQm.comp (measurable_id.prodMk measurable_const)).mul hw8m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h := hQS y (fun w => ENNReal.ofReal (w8 w)) hw8m.ennreal_ofReal (hfin y)
    refine lt_of_le_of_lt (lintegral_mono fun w => le_of_eq ?_) h.lt_top
    rw [enorm_mul, Real.enorm_eq_ofReal (hw80 w)]
  have hJ : Integrable (fun p : Phase × Phase => zsp5Q α χ R (F N) s p.1 p.2 * w8 p.1)
      (μ.prod μ) := by
    have hm : Measurable fun p : Phase × Phase => zsp5Q α χ R (F N) s p.1 p.2 * w8 p.1 :=
      hQm.mul (hw8m.comp measurable_fst)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm.enorm.aemeasurable]
    set g : Phase → ℝ≥0∞ := fun y =>
      ∫⁻ w, ‖zsp5Q α χ R (F N) s w y‖ₑ * ENNReal.ofReal (w8 w) ∂μ with hg
    have e : ∀ y, ∫⁻ w, ‖zsp5Q α χ R (F N) s w y * w8 w‖ₑ ∂μ = g y := fun y =>
      lintegral_congr fun w => by rw [enorm_mul, Real.enorm_eq_ofReal (hw80 w)]
    simp only [e]
    have hgm : Measurable g := by
      have h : Measurable fun q : Phase × Phase =>
          ‖zsp5Q α χ R (F N) s q.2 q.1‖ₑ * ENNReal.ofReal (w8 q.2) :=
        (hQm.comp measurable_swap).enorm.mul (hw8m.comp measurable_snd).ennreal_ofReal
      exact h.lintegral_prod_right'
    have hsqfin : ∫⁻ y, g y ^ 2 ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
        (hQop (fun w => ENNReal.ofReal (w8 w)) hw8m.ennreal_ofReal)
      have h := hfin 0
      exact ne_top_of_le_ne_top h (lintegral_mono fun w => le_mul_of_one_le_left zero_le
        le_add_self)
    have hle : ∀ y, g y ≤ g y ^ 2 + 1 := by
      intro y
      rcases le_total (g y) 1 with h | h
      · exact h.trans le_add_self
      · exact le_trans (by rw [sq]; exact le_mul_of_one_le_left zero_le h) le_self_add
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
    exact ENNReal.add_lt_top.2 ⟨hsqfin.lt_top, ENNReal.one_lt_top⟩
  -- the increments
  set L : ℝ := 2 * (B * R ^ (3 - α)) * (Cl / R) with hL
  have hR3 : 0 ≤ R ^ (3 - α) := Real.rpow_nonneg hR.le _
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hB hR3))
    (div_nonneg hCl hR.le)
  have hzero : ∀ x y, zspQuad D P R hR N hN s s x y = 0 := by
    intro x y
    have h : ∀ a b, zspPhys D P R hR N hN s s a b = 0 := fun a b =>
      (hz R hR N hN s hs).1 _ _
    simp [zspQuad, kernelComposition, h]
  have hinc : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      let G := fun x y => zspQuad D P R hR N hN s t x y - zspQuad D P R hR N hN s u x y
      MemLp (Function.uncurry G) 2 (μ.prod μ) ∧ IsSeparatelyCentred μ G ∧
        (∫ p, (G p.1 p.2) ^ 2 ∂μ.prod μ) ≤ (L * dist t u) ^ 2 := by
    intro t htI u huI G
    have ht := hsub htI
    have hu := hsub huI
    set K : Phase → Phase → ℝ := fun z w => (P R hR N hN).P s t z w - (P R hR N hN).P s u z w
      with hK
    set Hk : Phase → Phase → ℝ := fun x y => K (D.Φ 0 s x) (D.Φ 0 s y) with hHk
    have hKc : ∀ v ∈ profileTimeInterval T, Continuous fun p : Phase × Phase =>
        (P R hR N hN).P s v p.1 p.2 := fun v hv =>
      (hP.1 R hR N hN).comp_continuous (f := fun p : Phase × Phase => ((s, v), p))
        (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hs, hv⟩, mem_univ _⟩)
    have hKm : Measurable (Function.uncurry K) := ((hKc t ht).sub (hKc u hu)).measurable
    have hpush := hb.push N hN s hs 0 h0
    have hΦ2 : Measurable fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2) :=
      (hΦ.continuous.measurable.comp measurable_fst).prodMk
        (hΦ.continuous.measurable.comp measurable_snd)
    have hHm : Measurable (Function.uncurry Hk) := hKm.comp hΦ2
    have hμ0 : IsProbabilityMeasure (vlasovMeasure (F N) 0) := by
      have hZ0 := H.prob N 0 h0
      refine ⟨?_⟩
      unfold vlasovMeasure
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hZ0.2.1 (Eventually.of_forall hZ0.1), hZ0.2.2,
        ENNReal.ofReal_one]
    have hpush2 : MeasurePreserving (Prod.map (D.Φ 0 s) (D.Φ 0 s)) (μ.prod μ)
        ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) := hpush.prod hpush
    have hlp := hlip R hR hR1 N hN s hs t ht u hu
    dsimp only at hlp
    have hHmem : MemLp (Function.uncurry Hk) 2 (μ.prod μ) :=
      hlp.1.comp_measurePreserving hpush2
    have hHn : ∫ p, (Hk p.1 p.2) ^ 2 ∂μ.prod μ ≤ (Cl / R * dist t u) ^ 2 := by
      have hm : Measurable fun p : Phase × Phase => (K p.1 p.2) ^ 2 := hKm.pow_const 2
      have e := integral_map (μ := μ.prod μ) (φ := Prod.map (D.Φ 0 s) (D.Φ 0 s))
        hpush2.measurable.aemeasurable (f := fun p : Phase × Phase => (K p.1 p.2) ^ 2)
        hm.aestronglyMeasurable
      rw [hpush2.map_eq] at e
      exact e.symm.trans_le hlp.2
    have hKc0 := ((P R hR N hN).centred s hs t ht)
    have hKc0' := ((P R hR N hN).centred s hs u hu)
    have hKi : ∀ v ∈ profileTimeInterval T, ∀ z : Phase,
        Integrable (fun w => (P R hR N hN).P s v z w) (vlasovMeasure (F N) 0) := by
      intro v hv z
      have hF0i : Integrable (fun w => F N 0 w ^ (-(1 / 8 : ℝ))) (vlasovMeasure (F N) 0) := by
        obtain ⟨c, hc, h⟩ := hb.weight (1 / 8) (by norm_num) (by norm_num)
        refine ⟨((H.meas N 0 h0).pow_const _).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w =>
          Real.rpow_nonneg (htr.positive 0 h0 w).le _)]
        exact lt_of_le_of_lt (h N hN 0 h0).1 hc
      refine (hF0i.const_mul (CP R * F N 0 z ^ (-(1 / 8 : ℝ)))).mono'
        (((hKc v hv).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact hPb R hR N hN s hs v hv z w
    have hcentK : ∀ z : Phase, ∫ w, K z w ∂(vlasovMeasure (F N) 0) = 0 := by
      intro z
      rw [hK]
      dsimp only
      rw [integral_sub (hKi t ht z) (hKi u hu z), hKc0.1 z, hKc0'.1 z, sub_self]
    have hsymK : ∀ z w, K z w = K w z := by
      intro z w
      simp only [hK]
      rw [(P R hR N hN).symmetric s hs t ht z w, (P R hR N hN).symmetric s hs u hu z w]
    have hcentH : ∀ z, ∫ w, Hk z w ∂μ = 0 := by
      intro z
      have hm : Measurable fun w => K (D.Φ 0 s z) w :=
        hKm.comp (measurable_const.prodMk measurable_id)
      have e := integral_map (μ := μ) (φ := D.Φ 0 s) hpush.measurable.aemeasurable
        (f := fun w => K (D.Φ 0 s z) w) hm.aestronglyMeasurable
      rw [hpush.map_eq] at e
      exact e.symm.trans (hcentK _)
    have hsymH : ∀ z w, Hk z w = Hk w z := fun z w => hsymK _ _
    set b : Phase → ℝ := fun z => Real.sqrt (2 * CP R) * w8 z with hbdef
    have hHb : ∀ z w, |Hk z w| ≤ b z * b w := by
      intro z w
      have h1 := hPb R hR N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
      have h2 := hPb R hR N hN s hs u hu (D.Φ 0 s z) (D.Φ 0 s w)
      rw [hdens, hdens] at h1 h2
      have e : b z * b w = 2 * CP R * w8 z * w8 w := by
        rw [hbdef]
        dsimp only
        rw [show Real.sqrt (2 * CP R) * w8 z * (Real.sqrt (2 * CP R) * w8 w) =
          (Real.sqrt (2 * CP R) * Real.sqrt (2 * CP R)) * w8 z * w8 w by ring,
          Real.mul_self_sqrt (mul_nonneg (by norm_num) (hCP R))]
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      simp only [hw8]
      ring
    have hbm : Measurable b := hw8m.const_mul _
    have hb0 : ∀ z, 0 ≤ b z := fun z => mul_nonneg (Real.sqrt_nonneg _) (hw80 z)
    have hbi : Integrable b μ := hw8i.const_mul _
    have hQcent := hcent R hR hR1 N hN s hs
    have hJb : Integrable (fun p : Phase × Phase => zsp5Q α χ R (F N) s p.1 p.2 * b p.1)
        (μ.prod μ) := by
      refine (hJ.const_mul (Real.sqrt (2 * CP R))).congr (Eventually.of_forall fun p => ?_)
      simp only [hbdef]
      ring
    have hSb : ∀ y, Integrable (fun w => zsp5Q α χ R (F N) s w y * b w) μ := by
      intro y
      refine ((hQw y).const_mul (Real.sqrt (2 * CP R))).congr (Eventually.of_forall fun p => ?_)
      simp only [hbdef]
      ring
    have hA := zsp5_abstract (μ := μ) (H := Hk) (Q := zsp5Q α χ R (F N) s) (b := b) hHm hQm hbm
      hb0 hbi hHb ⟨hcentH, fun w => by simp only [hsymH _ w]; exact hcentH w⟩ hQcent hJb hSb
      (mul_nonneg hB hR3) hQop (mul_nonneg (div_nonneg hCl hR.le) dist_nonneg) hHmem hHn
    have eG : G = fun x y => (∫ w, Hk x w * zsp5Q α χ R (F N) s w y ∂μ) +
        ∫ w, zsp5Q α χ R (F N) s w x * Hk w y ∂μ := by
      funext x y
      have i1 := (hint R hR hR1 N hN s hs t ht x y)
      have i2 := (hint R hR hR1 N hN s hs u hu x y)
      have e1 : ∫ w, Hk x w * zsp5Q α χ R (F N) s w y ∂μ =
          (∫ w, zspPhys D P R hR N hN s t x w * zsp5Q α χ R (F N) s w y ∂μ) -
            ∫ w, zspPhys D P R hR N hN s u x w * zsp5Q α χ R (F N) s w y ∂μ := by
        rw [← integral_sub i1.1 i2.1]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hHk, hK, zspPhys]
        ring
      have e2 : ∫ w, zsp5Q α χ R (F N) s w x * Hk w y ∂μ =
          (∫ w, zsp5Q α χ R (F N) s w x * zspPhys D P R hR N hN s t w y ∂μ) -
            ∫ w, zsp5Q α χ R (F N) s w x * zspPhys D P R hR N hN s u w y ∂μ := by
        rw [← integral_sub i1.2 i2.2]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hHk, hK, zspPhys]
        ring
      rw [e1, e2]
      change (_ + _) - (_ + _) = _
      unfold kernelComposition transposedKernel zsp5Q
      ring
    rw [eG]
    refine ⟨hA.1, hA.2.1, hA.2.2.trans_eq ?_⟩
    rw [hL]
    ring
  obtain ⟨e, he, he', hbd⟩ := varSup_process_pair_envelope (μ := μ)
    (K := fun t => zspQuad D P R hR N hN s t) hT hsI hL0 hzero
    (fun t ht => hmeas R hR hR1 N hN s hs t (hsub ht))
    (fun x y => (hcont R hR hR1 N hN s hs x y).mono hsub) hinc N
  refine ⟨e, he, he'.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)),
    fun z t ht => hbd z t ⟨hsI.1.trans ht.1, ht.2⟩⟩
  have hR2 : R ^ (3 - α) / R = R ^ (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.rpow_add hR, Real.rpow_one,
      mul_div_assoc, div_self hR.ne', mul_one]
  rw [hL, ← hR2]
  ring

end RieszChaos.ProofsB
