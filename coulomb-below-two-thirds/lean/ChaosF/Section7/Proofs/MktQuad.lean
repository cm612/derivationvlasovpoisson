module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MktMass
public import ChaosF.Section5.Proofs.MidDyadicCount
public import ChaosF.Section7.Proofs.ArrProbeWindow

/-! # Job MKt, point (C), lemma F2: the quadruple event and its mass

`mkt_quad_set`: `w 1` makes a coarse visit of `w 0` on `[a₁,b₁]` (radius `20R`, speed `8L²`), `w 2` one on
`[m₁,m₂]` (radius `5R`, speed `8L²`), and `w 3` a fine visit of `w c` (`c ∈ {0,2}`) on `[t₁,t₂]`
(radius `r`, speed `U`). Its mark-law mass is at most
`C L⁴ (b₁-a₁) R² (m₂-m₁) R² (t₂-t₁) r² U min(1,U³)` (`mkt_quad_mass`), by `mkt_fubini_four` (F1) and
`mkt_fibre`. The velocity condition on all four labels of the brief is dropped (the set is larger).
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory
open scoped ENNReal

/-- The quadruple event (see the file header). -/
def mkt_quad_set (F : Pred) (N : ℕ) (s a₁ b₁ m₁ m₂ t₁ t₂ r U : ℝ) (c : Fin 4) : Set (Fin 4 → Phase) :=
  {w | (∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 1)).2‖ ≤ 8 * logScale N ^ 2) ∧
    (∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ 5 * scRf N ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 2)).2‖ ≤ 8 * logScale N ^ 2) ∧
    (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w c)).1 - (F.E.φ t s (w 3)).1‖ ≤ r ∧
      ‖(F.E.φ t s (w c)).2 - (F.E.φ t s (w 3)).2‖ ≤ U)}

/-- Product of three `ofReal`s of nonnegative reals. -/
theorem mkt_ofReal_mul3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c =
      ENNReal.ofReal (a * b * c) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb)]

set_option maxHeartbeats 800000 in
/-- **F2**: the mass of the quadruple event. -/
theorem mkt_quad_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a₁ b₁ m₁ m₂ t₁ t₂ r U : ℝ) (c : Fin 4),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → (c = 0 ∨ c = 2) →
      F.α ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ F.α + scTau N →
      F.α ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ F.α + scTau N →
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < r → 0 < U → r ≤ (t₂ - t₁) * U →
      20 * scRf N ≤ (b₁ - a₁) * (8 * logScale N ^ 2) →
      5 * scRf N ≤ (m₂ - m₁) * (8 * logScale N ^ 2) →
      MeasurableSet (mkt_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U c) ∧
      (Measure.pi fun _ : Fin 4 => RepulsiveChaos.markLaw F.E.f s) (mkt_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U c) ≤
        ENNReal.ofReal (C * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * scRf N ^ 2) *
          ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) := by
  obtain ⟨C₁, hC₁, M₁, hF⟩ := mkt_fibre P hP Bs T pad Cf cf
  obtain ⟨N₁, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨640000 * C₁ ^ 3, by positivity, max M₁ N₁, ?_⟩
  intro F N s a₁ b₁ m₁ m₂ t₁ t₂ r U c hN h hc ha₁ hab₁ hb₁ hm₁ hm₁m₂ hm₂ ht₁ ht₁t₂ ht₂ hr hU hru hyA hyB
  have hτpad := (hpad F N s (by omega) h).1
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hL : 1 ≤ logScale N := mid_logScale_one_le N (by have := h.two; omega)
  have hL8 : 0 < 8 * logScale N ^ 2 := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hL) 2)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hpp : 0 < pad := h.env.data.pad_pos
  have hT1 : F.α + scTau N < F.E.T + pad := by linarith [h.ok.order, h.ok.stop, hτpad]
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α + scTau N)) : j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hj.1, hpp], by linarith [hj.2, hT1]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, h.ok.length]⟩
  have hs : s ∈ paddedWindow F.E.T pad := hw s (hwin h.mem)
  have hI1 : Icc a₁ b₁ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hI2 : Icc m₁ m₂ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hI3 : Icc t₁ t₂ ⊆ paddedWindow F.E.T pad := fun j hj =>
    hw j ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts h.env.data.toDensData s hs).1
  have hp : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc a₁ b₁,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ 8 * logScale N ^ 2} :=
    mkt_visit_meas h.env.flow hs a₁ b₁ (20 * scRf N) (8 * logScale N ^ 2) hI1
  have hq : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc m₁ m₂,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ 5 * scRf N ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ 8 * logScale N ^ 2} :=
    mkt_visit_meas h.env.flow hs m₁ m₂ (5 * scRf N) (8 * logScale N ^ 2) hI2
  have hr' : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc t₁ t₂,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ r ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ U} :=
    mkt_visit_meas h.env.flow hs t₁ t₂ r U hI3
  have hmeas : MeasurableSet (mkt_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U c) := by
    have m01 : Measurable (fun w : Fin 4 → Phase => (w 0, w 1)) :=
      (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))
    have m02 : Measurable (fun w : Fin 4 → Phase => (w 0, w 2)) :=
      (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4))
    have mc3 : Measurable (fun w : Fin 4 → Phase => (w c, w 3)) :=
      (measurable_pi_apply c).prodMk (measurable_pi_apply (3 : Fin 4))
    exact (hp.preimage m01).inter ((hq.preimage m02).inter (hr'.preimage mc3))
  refine ⟨hmeas, ?_⟩
  unfold mkt_quad_set
  have hlen1 : 0 ≤ b₁ - a₁ := by linarith
  have hlen2 : 0 ≤ m₂ - m₁ := by linarith
  have hlen3 : 0 ≤ t₂ - t₁ := by linarith
  have hμ0 : 0 ≤ min 1 ((8 * logScale N ^ 2) ^ 3) := le_min zero_le_one (by positivity)
  have hμ1 : min 1 ((8 * logScale N ^ 2) ^ 3) ≤ 1 := min_le_left _ _
  have hX1 : 0 ≤ C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hlen1) (sq_nonneg _)) (mul_nonneg hL8.le hμ0)
  have hX2 : 0 ≤ C₁ * (m₂ - m₁) * (5 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hlen2) (sq_nonneg _)) (mul_nonneg hL8.le hμ0)
  have hX3 : 0 ≤ C₁ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hlen3) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (by positivity)))
  have h₁ : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2} ≤
      ENNReal.ofReal (C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3))) :=
    fun x => hF F N s a₁ b₁ (20 * scRf N) (8 * logScale N ^ 2) x (by omega) h ha₁ hab₁ hb₁
      (by positivity) hL8 hyA
  have h₂ : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 5 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2} ≤
      ENNReal.ofReal (C₁ * (m₂ - m₁) * (5 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3))) :=
    fun x => hF F N s m₁ m₂ (5 * scRf N) (8 * logScale N ^ 2) x (by omega) h hm₁ hm₁m₂ hm₂
      (by positivity) hL8 hyB
  have h₃ : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ U} ≤
      ENNReal.ofReal (C₁ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) :=
    fun x => hF F N s t₁ t₂ r U x (by omega) h ht₁ ht₁t₂ ht₂ hr hU hru
  refine (mkt_fubini_four _
    (fun x y : Phase => ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2)
    (fun x y : Phase => ∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 5 * scRf N ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2)
    (fun x y : Phase => ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ r ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ U)
    _ _ _ hp hq hr' h₁ h₂ h₃ c hc).trans ?_
  rw [mkt_ofReal_mul3 hX1 hX2]
  apply ENNReal.ofReal_le_ofReal
  have hC3 : 0 ≤ C₁ ^ 3 := pow_nonneg hC₁.le 3
  have hLL : 0 ≤ logScale N ^ 4 := by positivity
  have hBa : 0 ≤ (b₁ - a₁) * scRf N ^ 2 := mul_nonneg hlen1 (sq_nonneg _)
  have hBm : 0 ≤ (m₂ - m₁) * scRf N ^ 2 := mul_nonneg hlen2 (sq_nonneg _)
  have hCt : 0 ≤ (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg hlen3 (sq_nonneg _)) (mul_nonneg hU.le (le_min zero_le_one (by positivity)))
  have hT : 0 ≤ 640000 * C₁ ^ 3 * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * scRf N ^ 2) *
      ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3) hLL) hBa) hBm) hCt
  have key : C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) *
      (C₁ * (m₂ - m₁) * (5 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3))) *
      (C₁ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) =
      (640000 * C₁ ^ 3 * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * scRf N ^ 2) *
        ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) * (min 1 ((8 * logScale N ^ 2) ^ 3)) ^ 2 := by
    ring
  rw [key]
  exact mul_le_of_le_one_right hT (pow_le_one₀ hμ0 hμ1)

end ChaosF.Proofs
