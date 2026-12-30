module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.SignedTubeMass

/-! # Fibre masses of the triple clauses (Job TCL, point C)

* `tcl_fibre`: for a fixed phase `w₀`, the mark-law mass of the tube
  `{w | ∃ t ∈ [t₁,t₂], |x_{w₀}(t) - x_w(t)| ≤ r, |v_{w₀}(t) - v_w(t)| ≤ U}`
  is at most `C (t₂-t₁) r² U⁴`, for `r ≤ (t₂-t₁) U` and `1 ≤ U`.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory
open scoped ENNReal

/-- **Fibre mass** (point C) for the general speed `0 < U`: the bound carries `U * min(1, U³)`. -/
theorem tcl_fibre' (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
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
  have hlen : 0 ≤ t₂ - t₁ := by linarith
  have hDC : 216 * 1 * D ≤ C := by
    dsimp [C]
    have : D ≤ max 0 D := le_max_right _ _
    nlinarith
  have hm : 0 ≤ U * min 1 (U ^ 3) := mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3))
  calc _ = 216 * 1 * D * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) := by ring
    _ ≤ C * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) :=
        mul_le_mul_of_nonneg_right hDC (mul_nonneg (mul_nonneg hlen (sq_nonneg _)) hm)
    _ = C * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) := by ring

/-- **Fibre mass** (point C): one tube of the mark law, with a fixed base point `w₀`. -/
theorem tcl_fibre (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s t₁ t₂ r U : ℝ) (w₀ : Phase),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < r → 1 ≤ U → r ≤ (t₂ - t₁) * U →
      RepulsiveChaos.markLaw F.E.f s
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s w₀).1 - (F.E.φ t s w).1‖ ≤ r ∧
          ‖(F.E.φ t s w₀).2 - (F.E.φ t s w).2‖ ≤ U} ≤
        ENNReal.ofReal (C * (t₂ - t₁) * r ^ 2 * U ^ 4) := by
  obtain ⟨C, hC, N₀, h⟩ := tcl_fibre' P hP Bs T pad Cf cf
  refine ⟨C, hC, N₀, fun F N s t₁ t₂ r U w₀ hN hS ha1 hab hbτ hr0 hU hru => ?_⟩
  refine (h F N s t₁ t₂ r U w₀ hN hS ha1 hab hbτ hr0 (by linarith) hru).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hmin : min 1 (U ^ 3) = 1 := min_eq_left (one_le_pow₀ hU)
  have h3 : 1 ≤ U ^ 3 := one_le_pow₀ hU
  have hU4 : U ≤ U ^ 4 := by nlinarith
  have hpos : 0 ≤ (t₂ - t₁) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [hmin]
  calc C * (t₂ - t₁) * r ^ 2 * (U * 1) = C * ((t₂ - t₁) * r ^ 2) * U := by ring
    _ ≤ C * ((t₂ - t₁) * r ^ 2) * U ^ 4 := mul_le_mul_of_nonneg_left hU4 (mul_nonneg hC.le hpos)
    _ = C * (t₂ - t₁) * r ^ 2 * U ^ 4 := by ring

/-- Measurability of the joint visit event (position within `r`, velocity within `U`) in the pair of phases. -/
theorem tcl_visit_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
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

/-- Three labels with a common first label: the mass of the two-sided event is at most the product of the fibre bounds. -/
theorem tcl_fubini_three {Ω : Type*} [MeasurableSpace Ω]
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

/-- Measurability of the three-label event `{p(w₀,w₁) ∧ q(w₀,w₂)}` from measurability of the two pair events. -/
theorem tcl_pair_meas3 {Ω : Type*} [MeasurableSpace Ω] (p q : Ω → Ω → Prop)
    (hp : MeasurableSet {x : Ω × Ω | p x.1 x.2}) (hq : MeasurableSet {x : Ω × Ω | q x.1 x.2}) :
    MeasurableSet {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 2)} := by
  have h1 : Measurable (fun w : Fin 3 → Ω => (w (0 : Fin 3), w (1 : Fin 3))) :=
    (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3))
  have h2 : Measurable (fun w : Fin 3 → Ω => (w (0 : Fin 3), w (2 : Fin 3))) :=
    (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
  exact (hp.preimage h1).inter (hq.preimage h2)

/-- The support of the triple event in `Fin 3 → Phase`: `w₁` makes a coarse visit of `w₀` on `[a₁,b₁]`
(within `20R`, relative speed `4U₁`), and `w₂` meets the path of `w₀` on `[t₁,t₂]` (within `r`, speed `U`). -/
def tcl_triple_set (F : Pred) (N : ℕ) (s a₁ b₁ t₁ t₂ r U U₁ : ℝ) : Set (Fin 3 → Phase) :=
  {w | (∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 1)).2‖ ≤ 4 * U₁) ∧
    (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ r ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 2)).2‖ ≤ U)}

set_option maxHeartbeats 800000 in
/-- **Triple mass** for the general speed `0 < U` (point C): the event `tcl_triple_set` has measure at most
`C (b₁-a₁) R² U₁⁴ · (t₂-t₁) r² (U min(1,U³))` under the product of three mark laws; it is measurable. -/
theorem tcl_triple_mass' (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a₁ b₁ t₁ t₂ r U U₁ : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      F.α ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ F.α + scTau N → 1 ≤ U₁ →
      20 * scRf N ≤ (b₁ - a₁) * (4 * U₁) →
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < r → 0 < U → r ≤ (t₂ - t₁) * U →
      MeasurableSet (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ∧
      (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f s) (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ≤
        ENNReal.ofReal (C * (b₁ - a₁) * scRf N ^ 2 * U₁ ^ 4 * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) := by
  obtain ⟨C₁, hC₁, M₁, hF⟩ := tcl_fibre P hP Bs T pad Cf cf
  obtain ⟨C₂, hC₂, M₂, hG⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₁, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C₁ * C₂ * 102400, by positivity, M₁ + M₂ + N₁, ?_⟩
  intro F N s a₁ b₁ t₁ t₂ r U U₁ hN h ha₁ hab₁ hb₁ hU₁ hyU₁ ht₁ ht₁t₂ ht₂ hr hU0 hru
  have hτpad := (hpad F N s (by omega) h).1
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α + scTau N)) : j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hj.1], by linarith [h.ok.order, h.ok.stop, hj.2]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, h.ok.length]⟩
  have hs : s ∈ paddedWindow F.E.T pad := hw s (hwin h.mem)
  have hI1 : Icc a₁ b₁ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hI2 : Icc t₁ t₂ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts h.env.data.toDensData s hs).1
  have hF1 : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 4 * U₁} ≤
      ENNReal.ofReal (C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * (4 * U₁) ^ 4) := fun x =>
    hF F N s a₁ b₁ (20 * scRf N) (4 * U₁) x (by omega) h ha₁ hab₁ hb₁ (by linarith) (by linarith) hyU₁
  have hF2 : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ U} ≤
      ENNReal.ofReal (C₂ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) := fun x =>
    hG F N s t₁ t₂ r U x (by omega) h ht₁ ht₁t₂ ht₂ hr hU0 hru
  have hp : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc a₁ b₁,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ 4 * U₁} :=
    tcl_visit_meas h.env.flow hs a₁ b₁ (20 * scRf N) (4 * U₁) hI1
  have hq : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc t₁ t₂,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ r ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ U} :=
    tcl_visit_meas h.env.flow hs t₁ t₂ r U hI2
  have hset : tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁ =
      {w : Fin 3 → Phase | (∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 1)).2‖ ≤ 4 * U₁) ∧
      (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ r ∧
        ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 2)).2‖ ≤ U)} := rfl
  have hA0 : 0 ≤ C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * (4 * U₁) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (by linarith)) (sq_nonneg _)) (pow_nonneg (by linarith) _)
  have hB0 : 0 ≤ C₂ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₂.le (by linarith)) (sq_nonneg _))
      (mul_nonneg hU0.le (le_min zero_le_one (pow_nonneg hU0.le 3)))
  refine ⟨?_, ?_⟩
  · rw [hset]
    exact tcl_pair_meas3 (fun x y => ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 4 * U₁)
      (fun x z => ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s z).2‖ ≤ U) hp hq
  · rw [hset]
    have hfub := tcl_fubini_three (RepulsiveChaos.markLaw F.E.f s)
      (fun x y => ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 4 * U₁)
      (fun x z => ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s z).2‖ ≤ U)
      (ENNReal.ofReal (C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * (4 * U₁) ^ 4))
      (ENNReal.ofReal (C₂ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) hp hq hF1 hF2
    refine hfub.trans ?_
    rw [← ENNReal.ofReal_mul hA0]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    ring

/-- **Triple mass** (point C), speeds `1 ≤ U`: the bound `C (b₁-a₁) R² U₁⁴ · (t₂-t₁) r² U⁴`. -/
theorem tcl_triple_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a₁ b₁ t₁ t₂ r U U₁ : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      F.α ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ F.α + scTau N → 1 ≤ U₁ →
      20 * scRf N ≤ (b₁ - a₁) * (4 * U₁) →
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < r → 1 ≤ U → r ≤ (t₂ - t₁) * U →
      MeasurableSet (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ∧
      (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f s) (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ≤
        ENNReal.ofReal (C * (b₁ - a₁) * scRf N ^ 2 * U₁ ^ 4 * ((t₂ - t₁) * r ^ 2 * U ^ 4)) := by
  obtain ⟨C, hC, N₀, h⟩ := tcl_triple_mass' P hP Bs T pad Cf cf
  refine ⟨C, hC, N₀, fun F N s a₁ b₁ t₁ t₂ r U U₁ hN hS ha₁ hab₁ hb₁ hU₁ hyU₁ ht₁ ht₁t₂ ht₂ hr hU hru => ?_⟩
  obtain ⟨hm, hb⟩ := h F N s a₁ b₁ t₁ t₂ r U U₁ hN hS ha₁ hab₁ hb₁ hU₁ hyU₁ ht₁ ht₁t₂ ht₂ hr
    (by linarith) hru
  refine ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hmin : min 1 (U ^ 3) = 1 := min_eq_left (one_le_pow₀ hU)
  have h3 : 1 ≤ U ^ 3 := one_le_pow₀ hU
  have hU4 : U ≤ U ^ 4 := by nlinarith
  have hL : 0 ≤ b₁ - a₁ := by linarith
  have hpos : 0 ≤ (t₂ - t₁) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hnn : 0 ≤ C * (b₁ - a₁) * scRf N ^ 2 * U₁ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hL) (sq_nonneg _)) (pow_nonneg (by linarith) _)
  rw [hmin]
  apply mul_le_mul_of_nonneg_left _ hnn
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left hU4 hpos

end ChaosF.Proofs
