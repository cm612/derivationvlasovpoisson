module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgSrcC
public import ChaosF.Section7.Proofs.MktFourCls

/-! # Source clause, part D: the class of quadruples with a visit of radius `Y` (prefix `sts_`)

`sts_Q4`: the class of a quadruple `w` for the source clause: speeds `≤ L²`, a near pair `(w 2, w 3)` of the fine tube
on `[t₁,t₂]`, and a visit of `w 0` to `w 2` within radius `Y` during `[α,θ]`.
`sts_quad_mass`: the mass of the quadruple event (copy of `mkt_quad_mass`, the marked visit of radius `5R` replaced by
radius `Y` on `[m₁,m₂]`).
`sts_four_class` (U2): the additive count of the class, from `sts_count` (U1) with the mass of `sts_quad_mass`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The class predicate of the source clause (quadruple `w`, near pair `(2,3)`, visit `(0,2)` of radius `Y`). -/
def sts_Q4 (F : Pred) (N : ℕ) (s t₁ t₂ r U Y : ℝ) (w : Fin 4 → Phase) : Prop :=
  (∀ k, ‖(w k).2‖ ≤ logScale N ^ 2) ∧
    (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 2)).1 - (F.E.φ t s (w 3)).1‖ ≤ r ∧
      ‖(F.E.φ t s (w 2)).2 - (F.E.φ t s (w 3)).2‖ ≤ U) ∧
    (∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ Y)

/-- The quadruple event of the mass bound (copy of `mkt_quad_set` with radius `Y` for the marked visit). -/
def sts_quad_set (F : Pred) (N : ℕ) (s a₁ b₁ m₁ m₂ t₁ t₂ r U Y : ℝ) (c : Fin 4) : Set (Fin 4 → Phase) :=
  {w | (∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 1)).2‖ ≤ 8 * logScale N ^ 2) ∧
    (∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ Y ∧
      ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 2)).2‖ ≤ 8 * logScale N ^ 2) ∧
    (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w c)).1 - (F.E.φ t s (w 3)).1‖ ≤ r ∧
      ‖(F.E.φ t s (w c)).2 - (F.E.φ t s (w 3)).2‖ ≤ U)}

set_option maxHeartbeats 800000 in
/-- **Mass of the quadruple event with radius `Y`** (copy of `mkt_quad_mass`). -/
theorem sts_quad_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a₁ b₁ m₁ m₂ t₁ t₂ r U Y : ℝ) (c : Fin 4),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → (c = 0 ∨ c = 2) →
      F.α ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ F.α + scTau N →
      F.α ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ F.α + scTau N →
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < r → 0 < U → r ≤ (t₂ - t₁) * U → 0 < Y → Y ≤ (m₂ - m₁) * (8 * logScale N ^ 2) →
      20 * scRf N ≤ (b₁ - a₁) * (8 * logScale N ^ 2) →
      MeasurableSet (sts_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U Y c) ∧
      (Measure.pi fun _ : Fin 4 => RepulsiveChaos.markLaw F.E.f s) (sts_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U Y c) ≤
        ENNReal.ofReal (C * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * Y ^ 2) *
          ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) := by
  obtain ⟨C₁, hC₁, M₁, hF⟩ := mkt_fibre P hP Bs T pad Cf cf
  obtain ⟨N₁, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨25600 * C₁ ^ 3, by positivity, max M₁ N₁, ?_⟩
  intro F N s a₁ b₁ m₁ m₂ t₁ t₂ r U Y c hN h hc ha₁ hab₁ hb₁ hm₁ hm₁m₂ hm₂ ht₁ ht₁t₂ ht₂ hr hU hru hY hyB hyA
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
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ Y ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ 8 * logScale N ^ 2} :=
    mkt_visit_meas h.env.flow hs m₁ m₂ Y (8 * logScale N ^ 2) hI2
  have hr' : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc t₁ t₂,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ r ∧
      ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ U} :=
    mkt_visit_meas h.env.flow hs t₁ t₂ r U hI3
  have hmeas : MeasurableSet (sts_quad_set F N s a₁ b₁ m₁ m₂ t₁ t₂ r U Y c) := by
    have m01 : Measurable (fun w : Fin 4 → Phase => (w 0, w 1)) :=
      (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))
    have m02 : Measurable (fun w : Fin 4 → Phase => (w 0, w 2)) :=
      (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4))
    have mc3 : Measurable (fun w : Fin 4 → Phase => (w c, w 3)) :=
      (measurable_pi_apply c).prodMk (measurable_pi_apply (3 : Fin 4))
    exact (hp.preimage m01).inter ((hq.preimage m02).inter (hr'.preimage mc3))
  refine ⟨hmeas, ?_⟩
  unfold sts_quad_set
  have hlen1 : 0 ≤ b₁ - a₁ := by linarith
  have hlen2 : 0 ≤ m₂ - m₁ := by linarith
  have hlen3 : 0 ≤ t₂ - t₁ := by linarith
  have hμ0 : 0 ≤ min 1 ((8 * logScale N ^ 2) ^ 3) := le_min zero_le_one (by positivity)
  have hμ1 : min 1 ((8 * logScale N ^ 2) ^ 3) ≤ 1 := min_le_left _ _
  have hX1 : 0 ≤ C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hlen1) (sq_nonneg _)) (mul_nonneg hL8.le hμ0)
  have hX2 : 0 ≤ C₁ * (m₂ - m₁) * Y ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) :=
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
      {y : Phase | ∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ Y ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2} ≤
      ENNReal.ofReal (C₁ * (m₂ - m₁) * Y ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3))) :=
    fun x => hF F N s m₁ m₂ Y (8 * logScale N ^ 2) x (by omega) h hm₁ hm₁m₂ hm₂
      hY hL8 hyB
  have h₃ : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f s
      {y : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ U} ≤
      ENNReal.ofReal (C₁ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) :=
    fun x => hF F N s t₁ t₂ r U x (by omega) h ht₁ ht₁t₂ ht₂ hr hU hru
  refine (mkt_fubini_four _
    (fun x y : Phase => ∃ t ∈ Icc a₁ b₁, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2)
    (fun x y : Phase => ∃ t ∈ Icc m₁ m₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ Y ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 8 * logScale N ^ 2)
    (fun x y : Phase => ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ r ∧
      ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ U)
    _ _ _ hp hq hr' h₁ h₂ h₃ c hc).trans ?_
  rw [mkt_ofReal_mul3 hX1 hX2]
  apply ENNReal.ofReal_le_ofReal
  have hC3 : 0 ≤ C₁ ^ 3 := pow_nonneg hC₁.le 3
  have hLL : 0 ≤ logScale N ^ 4 := by positivity
  have hBa : 0 ≤ (b₁ - a₁) * scRf N ^ 2 := mul_nonneg hlen1 (sq_nonneg _)
  have hBm : 0 ≤ (m₂ - m₁) * Y ^ 2 := mul_nonneg hlen2 (sq_nonneg _)
  have hCt : 0 ≤ (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg hlen3 (sq_nonneg _)) (mul_nonneg hU.le (le_min zero_le_one (by positivity)))
  have hT : 0 ≤ 25600 * C₁ ^ 3 * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * Y ^ 2) *
      ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3) hLL) hBa) hBm) hCt
  have key : C₁ * (b₁ - a₁) * (20 * scRf N) ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3)) *
      (C₁ * (m₂ - m₁) * Y ^ 2 * ((8 * logScale N ^ 2) * min 1 ((8 * logScale N ^ 2) ^ 3))) *
      (C₁ * (t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3))) =
      (25600 * C₁ ^ 3 * logScale N ^ 4 * ((b₁ - a₁) * scRf N ^ 2) * ((m₂ - m₁) * Y ^ 2) *
        ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) * (min 1 ((8 * logScale N ^ 2) ^ 3)) ^ 2 := by
    ring
  rw [key]
  exact mul_le_of_le_one_right hT (pow_le_one₀ hμ0 hμ1)

set_option maxHeartbeats 800000 in
/-- **U2, the class** (`sts_four_class`): the families of quadruples of one class `e` with conflict degree `≤ D` have at
most `C L⁸ (z/R)² N⁴ τR² τY² (t₂-t₁) r² U min(1,U³) + C p (D+1)`, on one good event for all `D`. -/
theorem sts_four_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' →
      L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
        ∀ (t₁ t₂ r U Y : ι → ℝ),
          (∀ e, F.α ≤ t₁ e ∧ t₁ e ≤ t₂ e ∧ t₂ e ≤ F.α + scTau N ∧ 0 < r e ∧ 0 < U e ∧
            r e ≤ (t₂ e - t₁ e) * U e ∧ scRf N ≤ Y e ∧ Y e ≤ scTau N) →
          ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
            ∀ Z ∈ G, ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 4 → Fin N),
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) (fun k => Z (τ k))) →
              ∀ D : ℕ, (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℕ) ≤ D) →
                (𝒮.card : ℝ) ≤ C * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
                  (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
                  C * likelihoodScale N * (D + 1) := by
  obtain ⟨Cs, hCs, N₁, hcl⟩ := sts_count P hP Bs T pad Cf cf κ hκ 2 a ha q₀
  obtain ⟨Cq, hCq, N₂, hquad⟩ := sts_quad_mass P hP Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hR⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨Cs * (Cq + 1), mul_pos hCs (by linarith), N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι t₁ t₂ r U Y hpar
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hsmall := (hscales N (by omega) hS.two).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    linarith
  have h20 : 20 * scRf N ≤ scTau N := hR N (by omega)
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₁ e) (t₂ e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    obtain ⟨h1, _, h2, _⟩ := hpar e
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hImw : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    have ht' := hwin ht
    exact ⟨by linarith [hS.ok.start, ht'.1], by linarith [hS.ok.order, hS.ok.stop, ht'.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
  have hMe : ∀ e, M e = (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := by
    intro e; subst hMdef; rfl
  have hfac : ∀ e, 0 ≤ (t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)) := fun e => by
    obtain ⟨h1, h2, -, -, hU, -, -, -⟩ := hpar e
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3)))
  have hcond : ∀ e : ι, MeasurableSet {w | sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w →
        sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e)
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (2 + 2) * (Measure.pi fun _ : Fin (2 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    obtain ⟨h1, h2, h3', h4, hU, hru, hY1, hY2⟩ := hpar e
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : MeasurableSet {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
        have : {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} =
            ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
          ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
      have htube : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
          ‖(F.E.φ t (L.I.from' back) (w 2)).1 - (F.E.φ t (L.I.from' back) (w 3)).1‖ ≤ r e ∧
          ‖(F.E.φ t (L.I.from' back) (w 2)).2 - (F.E.φ t (L.I.from' back) (w 3)).2‖ ≤ U e} := by
        have hm := tcl_visit_meas hS.env.flow hs (t₁ e) (t₂ e) (r e) (U e) (hI e)
        have hmeas : Measurable (fun w : Fin 4 → Phase => (w 2, w 3)) :=
          (measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply 3)
        refine (congrArg MeasurableSet ?_).mp (hm.preimage hmeas)
        ext w
        rfl
      have hmw : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc F.α F.θ,
          ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 2)).1‖ ≤ Y e} := by
        have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc F.α F.θ,
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ Y e ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n} := fun n =>
          tcl_visit_meas hS.env.flow hs F.α F.θ (Y e) n hImw
        have hU' : MeasurableSet (⋃ n : ℕ, {x : Phase × Phase | ∃ t ∈ Icc F.α F.θ,
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ Y e ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n}) :=
          MeasurableSet.iUnion hm
        have h02 : Measurable (fun w : Fin 4 → Phase => (w (0 : Fin 4), w (2 : Fin 4))) :=
          (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4))
        refine (congrArg MeasurableSet ?_).mp (hU'.preimage h02)
        ext w
        simp only [Set.preimage_iUnion, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, t, ht, h1, -⟩
          exact ⟨t, ht, h1⟩
        · rintro ⟨t, ht, h1⟩
          obtain ⟨n, hn⟩ := exists_nat_ge
            ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 2)).2‖
          exact ⟨n, t, ht, h1, hn⟩
      unfold sts_Q4
      rw [Set.ofPred_and, Set.ofPred_and]
      exact hsp.inter (htube.inter hmw)
    · rintro w ξ - ⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h2' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
        Function.update_of_ne (by decide) _ _
      have h3'' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 3 = w 3 :=
        Function.update_of_ne (by decide) _ _
      refine ⟨fun k => ?_, ⟨t, ht, by rwa [h2', h3''], by rwa [h2', h3'']⟩, ⟨t', ht', by rwa [h0, h2']⟩⟩
      by_cases hk : k = 1
      · subst hk; rw [Function.update_self]; exact hsp 1
      · rw [Function.update_of_ne hk]; exact hsp k
    · rw [hMe e]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq.le
        (pow_nonneg hL0 _)) (mul_nonneg hτ.le (sq_nonneg _))) (mul_nonneg hτ.le (sq_nonneg _)))
        (hfac e))
    · have hsub : {w : Fin 4 → Phase | sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
          sts_quad_set F N (L.I.from' back) F.α (F.α + scTau N) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e)
            (Y e) 2 := by
        rintro w ⟨⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩, -, t'', ht'', -, -, hx01⟩
        have ht'2 : t' ∈ Icc F.α (F.α + scTau N) := hwin ht'
        have ht''2 : t'' ∈ Icc F.α (F.α + scTau N) := hwin ht''
        refine ⟨⟨t'', ht''2, hx01, ?_⟩, ⟨t', ht'2, hm, ?_⟩, ⟨t, ht, hx, hv⟩⟩
        · have h0 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 0) t'' ht''2 hτpad
          have h1' := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 1) t'' ht''2 hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 1])
        · have h0 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 0) t' ht'2 hτpad
          have h2'' := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 2) t' ht'2 hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 2])
      have hyA : 20 * scRf N ≤ (F.α + scTau N - F.α) * (8 * logScale N ^ 2) := by
        rw [add_sub_cancel_left]; nlinarith
      have hyB : Y e ≤ (F.α + scTau N - F.α) * (8 * logScale N ^ 2) := by
        rw [add_sub_cancel_left]; nlinarith
      have hYpos : 0 < Y e := lt_of_lt_of_le hRf hY1
      have hm := (hquad F N (L.I.from' back) F.α (F.α + scTau N) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e)
        (Y e) 2 (by omega) hS (Or.inr rfl) le_rfl (by linarith) le_rfl le_rfl (by linarith) le_rfl h1 h2 h3'
        h4 hU hru hYpos hyB hyA).2
      rw [add_sub_cancel_left] at hm
      have hN4 : (N : ℝ≥0∞) ^ (2 + 2) = ENNReal.ofReal ((N : ℝ) ^ 4) := by
        rw [ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
      have hmu := (measure_mono hsub).trans hm
      have hb0 : 0 ≤ Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
          ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))) := by
        have hl4 : 0 ≤ logScale N ^ 4 := by positivity
        have hl5 : 0 ≤ scTau N * scRf N ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        have hlt : 0 ≤ scTau N * Y e ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq.le hl4) hl5) hlt) (hfac e)
      have hfinal : ENNReal.ofReal (Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
          ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * (N : ℝ≥0∞) ^ (2 + 2) = ENNReal.ofReal (M e) := by
        rw [hN4, ← ENNReal.ofReal_mul hb0, hMe e]
        congr 1
        ring
      rw [mul_comm]
      calc _ ≤ ENNReal.ofReal (Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
            ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * (N : ℝ≥0∞) ^ (2 + 2) := by gcongr
        _ = ENNReal.ofReal (M e) := hfinal
  obtain ⟨G, hG, hGp⟩ := hcl F N L back (by omega) hS ha1 hab hbT hTθ ι hι
    (fun e w => sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w)
    (fun e w => sts_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) (Y e) w) M hcond
  refine ⟨G, hG, fun Z hZ e z hz 𝒮 hlab D hD => ?_⟩
  have key := hGp Z hZ e z hz 𝒮 hlab D hD
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hX0 : 0 ≤ (N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ.le (sq_nonneg _)))
      (mul_nonneg hτ.le (sq_nonneg _))) (hfac e)
  have hXe : 0 ≤ (z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := mul_nonneg (sq_nonneg _) hX0
  have hl4 : logScale N ^ 4 ≤ logScale N ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have hA : Cs * ((z / scRf N) ^ 2 * M e) = Cs * Cq * logScale N ^ 4 * ((z / scRf N) ^ 2 *
      ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) := by
    rw [hMe e]; ring
  have h1 : Cs * Cq ≤ Cs * (Cq + 1) := mul_le_mul_of_nonneg_left (by linarith) hCs.le
  have h2 : Cs * Cq * logScale N ^ 4 ≤ Cs * (Cq + 1) * logScale N ^ 8 :=
    mul_le_mul h1 hl4 (pow_nonneg hL0 4) (mul_nonneg hCs.le (by linarith))
  have hB := mul_le_mul_of_nonneg_right h2 hXe
  have hC : Cs * likelihoodScale N * (D + 1) ≤ Cs * (Cq + 1) * likelihoodScale N * (D + 1) := by
    have : Cs ≤ Cs * (Cq + 1) := le_mul_of_one_le_right hCs.le (by linarith)
    have hD1 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp0) hD1
  calc ((𝒮.card : ℕ) : ℝ) ≤ Cs * ((z / scRf N) ^ 2 * M e + likelihoodScale N * (D + 1)) := key
    _ = Cs * ((z / scRf N) ^ 2 * M e) + Cs * likelihoodScale N * (D + 1) := by ring
    _ ≤ Cs * (Cq + 1) * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
          (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
          Cs * (Cq + 1) * likelihoodScale N * (D + 1) := by
        rw [hA]; linarith [hB, hC]
    _ = Cs * (Cq + 1) * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
          (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
          Cs * (Cq + 1) * likelihoodScale N * (D + 1) := rfl

end ChaosF.Proofs
