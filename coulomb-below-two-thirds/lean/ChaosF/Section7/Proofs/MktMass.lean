module

public import ChaosF.Gen.DensBasicE
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.SignedTubeMass

/-! # Job MKt, point (C), lemma F1: Fubini bound for quadruples

`mkt_fubini_four`: for a probability measure `μ` and relations `p, q, r` with fibre bounds
`D₁, D₂, D₃` (first argument fixed), the product mass of the event
`p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w c) (w 3)` (`c = 0` or `c = 2`) is at most `D₁ D₂ D₃`.
The label `w 3` is integrated first (its fibre is `D₃`), the remaining triple is `mkt_fubini_three`.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory
open scoped ENNReal

/-- Three labels with a common first label (copy of `tcl_fubini_three`, self-contained). -/
theorem mkt_fubini_three {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : Ω → Ω → Prop) (D₁ D₂ : ℝ≥0∞)
    (hp : MeasurableSet {x : Ω × Ω | p x.1 x.2}) (hq : MeasurableSet {x : Ω × Ω | q x.1 x.2})
    (h₁ : ∀ x, μ {y | p x y} ≤ D₁) (h₂ : ∀ x, μ {z | q x z} ≤ D₂) :
    (Measure.pi fun _ : Fin 3 => μ) {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2)} ≤ D₁ * D₂ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  let S : Set (Ω × (Fin 2 → Ω)) := {z | p z.1 (z.2 0) ∧ q z.1 (z.2 1)}
  have hS : MeasurableSet S :=
    (hp.preimage (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd))).inter
      (hq.preimage (measurable_fst.prodMk ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)))
  have h01 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have h02 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have hE : {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2)} = e ⁻¹' S := by
    ext w
    show (p (w 0) (w 1) ∧ q (w 0) (w 2)) ↔
      (p (w 0) (w ((0 : Fin 3).succAbove 0)) ∧ q (w 0) (w ((0 : Fin 3).succAbove 1)))
    rw [h01, h02]
  have hμS : (Measure.pi fun _ : Fin 3 => μ) {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2)} =
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) S := by
    rw [hE]
    exact he.measure_preimage hS.nullMeasurableSet
  rw [hμS, Measure.prod_apply hS]
  have hfib : ∀ x : Ω, (Measure.pi fun _ : Fin 2 => μ) (Prod.mk x ⁻¹' S) ≤ D₁ * D₂ := by
    intro x
    have hpx : MeasurableSet {y : Ω | p x y} := hp.preimage (measurable_const.prodMk measurable_id)
    have hqx : MeasurableSet {z : Ω | q x z} := hq.preimage (measurable_const.prodMk measurable_id)
    have hv : Prod.mk x ⁻¹' S = (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Ω) ⁻¹'
        ({y | p x y} ×ˢ {z | q x z}) := by
      ext v
      simp [S, MeasurableEquiv.piFinTwo_apply]
    rw [hv, (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).measure_preimage (hpx.prod hqx).nullMeasurableSet,
      Measure.prod_prod]
    exact mul_le_mul' (h₁ x) (h₂ x)
  calc _ ≤ ∫⁻ _x, D₁ * D₂ ∂μ := lintegral_mono hfib
    _ = D₁ * D₂ := by simp

/-- **F1 (Fubini for quadruples)**, with the last label integrated first. The index `j : Fin 3`
selects the coordinate `w (succAbove 3 j)` of the first three labels. -/
theorem mkt_fubini_four_aux {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q r : Ω → Ω → Prop) (D₁ D₂ D₃ : ℝ≥0∞)
    (hp : MeasurableSet {x : Ω × Ω | p x.1 x.2}) (hq : MeasurableSet {x : Ω × Ω | q x.1 x.2})
    (hr : MeasurableSet {x : Ω × Ω | r x.1 x.2})
    (h₁ : ∀ x, μ {y | p x y} ≤ D₁) (h₂ : ∀ x, μ {z | q x z} ≤ D₂) (h₃ : ∀ x, μ {y | r x y} ≤ D₃)
    (j : Fin 3) :
    (Measure.pi fun _ : Fin 4 => μ) {w : Fin 4 → Ω |
        p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w (Fin.succAbove 3 j)) (w 3)} ≤ D₁ * D₂ * D₃ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Ω) 3
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 3
  let S : Set (Ω × (Fin 3 → Ω)) := {z | p (z.2 0) (z.2 1) ∧ q (z.2 0) (z.2 2) ∧ r (z.2 j) z.1}
  have hS : MeasurableSet S := by
    have m1 : Measurable (fun z : Ω × (Fin 3 → Ω) => (z.2 0, z.2 1)) :=
      ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd).prodMk
        ((measurable_pi_apply (1 : Fin 3)).comp measurable_snd)
    have m2 : Measurable (fun z : Ω × (Fin 3 → Ω) => (z.2 0, z.2 2)) :=
      ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd).prodMk
        ((measurable_pi_apply (2 : Fin 3)).comp measurable_snd)
    have m3 : Measurable (fun z : Ω × (Fin 3 → Ω) => (z.2 j, z.1)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst
    exact (hp.preimage m1).inter ((hq.preimage m2).inter (hr.preimage m3))
  have k0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have k1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have k2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hE : {w : Fin 4 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w (Fin.succAbove 3 j)) (w 3)} =
      e ⁻¹' S := by
    ext w
    show (p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w (Fin.succAbove 3 j)) (w 3)) ↔
      (p (w ((3 : Fin 4).succAbove 0)) (w ((3 : Fin 4).succAbove 1)) ∧
        q (w ((3 : Fin 4).succAbove 0)) (w ((3 : Fin 4).succAbove 2)) ∧
        r (w ((3 : Fin 4).succAbove j)) (w 3))
    rw [k0, k1, k2]
  have hμS : (Measure.pi fun _ : Fin 4 => μ) {w : Fin 4 → Ω |
      p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w (Fin.succAbove 3 j)) (w 3)} =
      (μ.prod (Measure.pi fun _ : Fin 3 => μ)) S := by
    rw [hE]
    exact he.measure_preimage hS.nullMeasurableSet
  rw [hμS, Measure.prod_apply_symm hS]
  have hA : MeasurableSet {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)} := by
    have m1 : Measurable (fun v : Fin 3 → Ω => (v 0, v 1)) :=
      (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3))
    have m2 : Measurable (fun v : Fin 3 → Ω => (v 0, v 2)) :=
      (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    exact (hp.preimage m1).inter (hq.preimage m2)
  have hfib : ∀ v : Fin 3 → Ω, μ ((fun x => (x, v)) ⁻¹' S) ≤
      {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)}.indicator (fun _ => D₃) v := by
    intro v
    by_cases hv : p (v 0) (v 1) ∧ q (v 0) (v 2)
    · rw [Set.indicator_of_mem (show v ∈ {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)} from hv)]
      refine (measure_mono ?_).trans (h₃ (v j))
      intro x hx
      exact hx.2.2
    · rw [Set.indicator_of_notMem (show v ∉ {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)} from hv)]
      have : (fun x => (x, v)) ⁻¹' S = ∅ := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_empty_iff_false, iff_false]
        exact fun h => hv ⟨h.1, h.2.1⟩
      rw [this, measure_empty]
  calc _ ≤ ∫⁻ v, {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)}.indicator (fun _ => D₃) v
        ∂(Measure.pi fun _ : Fin 3 => μ) := lintegral_mono hfib
    _ = D₃ * (Measure.pi fun _ : Fin 3 => μ) {v : Fin 3 → Ω | p (v 0) (v 1) ∧ q (v 0) (v 2)} :=
        lintegral_indicator_const hA D₃
    _ ≤ D₃ * (D₁ * D₂) := mul_le_mul' le_rfl (mkt_fubini_three μ p q D₁ D₂ hp hq h₁ h₂)
    _ = D₁ * D₂ * D₃ := by ring

/-- **F1**: the quadruple event with `c ∈ {0, 2}` has product mass at most `D₁ D₂ D₃`. -/
theorem mkt_fubini_four {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q r : Ω → Ω → Prop) (D₁ D₂ D₃ : ℝ≥0∞)
    (hp : MeasurableSet {x : Ω × Ω | p x.1 x.2}) (hq : MeasurableSet {x : Ω × Ω | q x.1 x.2})
    (hr : MeasurableSet {x : Ω × Ω | r x.1 x.2})
    (h₁ : ∀ x, μ {y | p x y} ≤ D₁) (h₂ : ∀ x, μ {z | q x z} ≤ D₂) (h₃ : ∀ x, μ {y | r x y} ≤ D₃)
    (c : Fin 4) (hc : c = 0 ∨ c = 2) :
    (Measure.pi fun _ : Fin 4 => μ) {w : Fin 4 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2) ∧ r (w c) (w 3)} ≤
      D₁ * D₂ * D₃ := by
  rcases hc with rfl | rfl
  · exact mkt_fubini_four_aux μ p q r D₁ D₂ D₃ hp hq hr h₁ h₂ h₃ 0
  · exact mkt_fubini_four_aux μ p q r D₁ D₂ D₃ hp hq hr h₁ h₂ h₃ 2

/-- Measurability of the joint visit event (position within `r`, velocity within `U`) in the pair of phases. -/
theorem mkt_visit_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a e r U : ℝ)
    (hI : Icc a e ⊆ paddedWindow T pad) :
    MeasurableSet {p : Phase × Phase | ∃ t ∈ Icc a e,
      ‖(φ t s p.1).1 - (φ t s p.2).1‖ ≤ r ∧ ‖(φ t s p.1).2 - (φ t s p.2).2‖ ≤ U} := by
  haveI : CompactSpace (Icc a e) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : ContinuousOn (fun u : ℝ × ℝ × Phase => φ u.1 u.2.1 u.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ univ)) := hφ.joint_continuous
  have hc1 : Continuous (fun q : (Phase × Phase) × Icc a e => ((q.2 : ℝ), s, q.1.1)) :=
    (continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_fst.comp continuous_fst))
  have hc2 : Continuous (fun q : (Phase × Phase) × Icc a e => ((q.2 : ℝ), s, q.1.2)) :=
    (continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_fst))
  have e1 : Continuous (fun q : (Phase × Phase) × Icc a e => φ (q.2 : ℝ) s q.1.1) :=
    hg.comp_continuous hc1 (fun q => ⟨hI q.2.2, hs, mem_univ _⟩)
  have e2 : Continuous (fun q : (Phase × Phase) × Icc a e => φ (q.2 : ℝ) s q.1.2) :=
    hg.comp_continuous hc2 (fun q => ⟨hI q.2.2, hs, mem_univ _⟩)
  have hH : Continuous (fun q : (Phase × Phase) × Icc a e =>
      ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖) :=
    ((continuous_fst.comp e1).sub (continuous_fst.comp e2)).norm
  have hV : Continuous (fun q : (Phase × Phase) × Icc a e =>
      ‖(φ (q.2 : ℝ) s q.1.1).2 - (φ (q.2 : ℝ) s q.1.2).2‖) :=
    ((continuous_snd.comp e1).sub (continuous_snd.comp e2)).norm
  have hCl : IsClosed {q : (Phase × Phase) × Icc a e |
      ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖ ≤ r ∧
      ‖(φ (q.2 : ℝ) s q.1.1).2 - (φ (q.2 : ℝ) s q.1.2).2‖ ≤ U} :=
    (isClosed_le hH continuous_const).inter (isClosed_le hV continuous_const)
  have hE : {p : Phase × Phase | ∃ t ∈ Icc a e, ‖(φ t s p.1).1 - (φ t s p.2).1‖ ≤ r ∧
      ‖(φ t s p.1).2 - (φ t s p.2).2‖ ≤ U} =
      Prod.fst '' {q : (Phase × Phase) × Icc a e |
        ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖ ≤ r ∧
        ‖(φ (q.2 : ℝ) s q.1.1).2 - (φ (q.2 : ℝ) s q.1.2).2‖ ≤ U} := by
    ext p
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(p, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨p', t⟩, h, rfl⟩
      exact ⟨t.1, t.2, h⟩
  rw [hE]
  exact (isClosedMap_fst_of_compactSpace _ hCl).measurableSet

/-- **Fibre mass** (point C) for the general speed `0 < U`: the bound carries `U * min(1, U³)`. -/
theorem mkt_fibre (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s t₁ t₂ r U : ℝ) (w₀ : Phase),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < r → 0 < U → r ≤ (t₂ - t₁) * U →
      RepulsiveChaos.markLaw F.E.f s
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s w₀).1 - (F.E.φ t s w).1‖ ≤ r ∧
          ‖(F.E.φ t s w₀).2 - (F.E.φ t s w).2‖ ≤ U} ≤
        ENNReal.ofReal (C * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) := by
  obtain ⟨N₁, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₂, hscales⟩ := pth_work_scales Cf
  let D := coarseMassK Cf cf + Cf * RepulsiveChaos.spatialBallConstant ^ 2
  let C := 1 + 216 * max 0 D
  have hC : 0 < C := by
    have : 0 ≤ max 0 D := le_max_left _ _
    dsimp [C]
    positivity
  refine ⟨C, hC, N₁ + N₂, ?_⟩
  intro F N s t₁ t₂ r U w₀ hN h ha1 hab hbτ hr0 hU hru
  have hτpad := (hpad F N s (by omega) h).1
  have hsmall := (hscales N (by omega) h.two).1
  have hCf := h.env.data.C_pos
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α + scTau N)) :
      j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hj.1], by linarith [h.ok.order, h.ok.stop, hj.2]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, h.ok.length]⟩
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hB₁ : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hratio : 0 ≤ scRf N / scTau N := div_nonneg (Real.rpow_pos_of_pos hn _).le hτ.le
  have hCτ : Cf * scTau N ≤ 1 / 4 := by linarith
  have hwSmall : Cf * scTau N ^ 2 ≤ 1 / 4 := by
    have hnon : 0 ≤ Cf * scTau N := by positivity
    have hprod := mul_le_mul_of_nonneg_left hτ₁ hnon
    nlinarith
  have hsub : Cf * (t₂ - t₁) ^ 2 ≤ 1 / 4 := by
    have hl0 : 0 ≤ t₂ - t₁ := by linarith
    have hl1 : t₂ - t₁ ≤ scTau N := by linarith
    have hsq : (t₂ - t₁) ^ 2 ≤ scTau N ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hCf.le]
  have hs := hw s (hwin h.mem)
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts h.env.data.toDensData s hs).1
  have hI : Icc t₁ t₂ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hμ : RepulsiveChaos.markLaw F.E.f s ≤
      ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by
    simp
  have hmono := S7.signed_tube_mass (a := t₁) (b := t₂) (y := r) (u := U) h.env.data h.env.flow hs hI hsub
    hr0 hU hru (RepulsiveChaos.markLaw F.E.f s) 1 zero_le_one hμ w₀
  refine hmono.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 ≤ D := add_nonneg (coarseMassK_nonneg Cf cf hCf.le) (by positivity)
  have hlen : 0 ≤ t₂ - t₁ := by linarith
  have hX : 0 ≤ (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg hlen (sq_nonneg _)) (mul_nonneg hU.le (le_min zero_le_one (by positivity)))
  have hC1 : 216 * 1 * D ≤ C := by
    dsimp [C]
    have : D ≤ max 0 D := le_max_right _ _
    nlinarith
  calc _ = (216 * 1 * D) * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) := by ring
    _ ≤ C * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) := mul_le_mul_of_nonneg_right hC1 hX
    _ = C * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) := by ring

end ChaosF.Proofs
