module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrHatDefs

/-! # The translated class bound for marked triples -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

/-- The tube mass argument needs the flow and the time scales from `Setup`. -/
private theorem arr_hat_mks_fibre' (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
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
private theorem arr_hat_mks_fibre (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s t₁ t₂ r U : ℝ) (w₀ : Phase),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < r → 1 ≤ U → r ≤ (t₂ - t₁) * U →
      RepulsiveChaos.markLaw F.E.f s
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s w₀).1 - (F.E.φ t s w).1‖ ≤ r ∧
          ‖(F.E.φ t s w₀).2 - (F.E.φ t s w).2‖ ≤ U} ≤
        ENNReal.ofReal (C * (t₂ - t₁) * r ^ 2 * U ^ 4) := by
  obtain ⟨C, hC, N₀, h⟩ := arr_hat_mks_fibre' P Bs T pad Cf cf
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

private theorem arr_hat_mks_mass (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a₁ b₁ t₁ t₂ r U U₁ : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      F.α ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ F.α + scTau N → 1 ≤ U₁ →
      20 * scRf N ≤ (b₁ - a₁) * (4 * U₁) →
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < r → 0 < U → r ≤ (t₂ - t₁) * U →
      MeasurableSet (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ∧
      (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f s) (tcl_triple_set F N s a₁ b₁ t₁ t₂ r U U₁) ≤
        ENNReal.ofReal (C * (b₁ - a₁) * scRf N ^ 2 * U₁ ^ 4 * ((t₂ - t₁) * r ^ 2 * (U * min 1 (U ^ 3)))) := by
  obtain ⟨C₁, hC₁, M₁, hF⟩ := arr_hat_mks_fibre P Bs T pad Cf cf
  obtain ⟨C₂, hC₂, M₂, hG⟩ := arr_hat_mks_fibre' P Bs T pad Cf cf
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

theorem arr_hat_mks_triple (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hClass : arr_hat_Class P Bs T pad Cf cf κ χ) :
    arr_hat_Triple P Bs T pad Cf cf κ χ := by
  intro a ha q₀ C₁ m₁
  obtain ⟨Ct, hCt, m, N₁, hcl⟩ := hClass 1 a ha q₀ C₁ m₁
  obtain ⟨Cm, hCm, N₂, hmass⟩ := arr_hat_mks_mass P Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hR⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨Ct * (Cm + 1), by positivity, m + 8, N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L hN hS hRestart ι _ hι hιlog t₁ t₂ r V U hpar
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N L.I.a (by omega) hS).1
  have hsmall := (hscales N (by omega) hS.two).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    linarith
  have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
    nlinarith
  have h20 : 20 * scRf N ≤ scTau N := hR N (by omega)
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : L.I.a ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₁ e) (t₂ e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    obtain ⟨h1, _, h2, _⟩ := hpar e
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 3 * (Cm * scTau N * scRf N ^ 2 * (logScale N ^ 2) ^ 4 *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
  have hfac : ∀ e, 0 ≤ (t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)) := fun e => by
    obtain ⟨_, h12, _, _, hU, _, _⟩ := hpar e
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3)))
  have hcond : ∀ e : ι, MeasurableSet {w | tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w →
        tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e)
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (1 + 2) * (Measure.pi fun _ : Fin (1 + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
        {w | tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    obtain ⟨hα, h12, hτ2, hr, hU, hrU, hVU⟩ := hpar e
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : MeasurableSet {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
        have : {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} =
            ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
          ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
      have hV : MeasurableSet {w : Fin 3 → Phase | ‖(w 0).2 - (w 2).2‖ ≤ V e} :=
        measurableSet_le ((measurable_pi_apply (0 : Fin 3)).snd.sub
          (measurable_pi_apply (2 : Fin 3)).snd).norm measurable_const
      have hvis : MeasurableSet {w : Fin 3 → Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
          ‖(F.E.φ t L.I.a (w 0)).1 - (F.E.φ t L.I.a (w 2)).1‖ ≤ r e} := by
        -- the visit without speed restriction is a countable union of restricted visits
        have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
            ‖(F.E.φ t L.I.a x.1).1 - (F.E.φ t L.I.a x.2).1‖ ≤ r e ∧
            ‖(F.E.φ t L.I.a x.1).2 - (F.E.φ t L.I.a x.2).2‖ ≤ n} := fun n =>
          tcl_visit_meas hS.env.flow hs (t₁ e) (t₂ e) (r e) n (hI e)
        have hU' : MeasurableSet (⋃ n : ℕ, {x : Phase × Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
            ‖(F.E.φ t L.I.a x.1).1 - (F.E.φ t L.I.a x.2).1‖ ≤ r e ∧
            ‖(F.E.φ t L.I.a x.1).2 - (F.E.φ t L.I.a x.2).2‖ ≤ n}) :=
          MeasurableSet.iUnion hm
        have h02 : Measurable (fun w : Fin 3 → Phase => (w (0 : Fin 3), w (2 : Fin 3))) :=
          (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
        refine (congrArg MeasurableSet ?_).mp (hU'.preimage h02)
        ext w
        simp only [Set.preimage_iUnion, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, t, ht, h1, -⟩
          exact ⟨t, ht, h1⟩
        · rintro ⟨t, ht, h1⟩
          obtain ⟨n, hn⟩ := exists_nat_ge
            ‖(F.E.φ t L.I.a (w 0)).2 - (F.E.φ t L.I.a (w 2)).2‖
          exact ⟨n, t, ht, h1, hn⟩
      exact hsp.inter (hV.inter hvis)
    · rintro w ξ - ⟨hsp, hV, hvis⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h2 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
        Function.update_of_ne (by decide) _ _
      refine ⟨fun k => ?_, by rwa [h0, h2], by rwa [h0, h2]⟩
      by_cases hk : k = 1
      · subst hk; rw [Function.update_self]; exact hsp 1
      · rw [Function.update_of_ne hk]; exact hsp k
    · rw [hMdef]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm.le hτ.le)
        (sq_nonneg _)) (pow_nonneg (by positivity) _)) (hfac e))
    · have hsub : {w : Fin 3 → Phase | tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N} ⊆
          tcl_triple_set F N L.I.a F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e) (logScale N ^ 2) := by
        rintro w ⟨⟨hsp, hV, t', ht', hvis⟩, -, t, ht, -, -, hx⟩
        refine ⟨⟨t, hwin ht, hx, ?_⟩, ⟨t', ht', hvis, ?_⟩⟩
        · have h0 := tasm_speed L.I.a P Bs T pad Cf cf hS (w 0) t (hwin ht) hτpad
          have h1 := tasm_speed L.I.a P Bs T pad Cf cf hS (w 1) t (hwin ht) hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 1])
        · have ht'' : t' ∈ Icc F.α (F.α + scTau N) := ⟨hα.trans ht'.1, ht'.2.trans hτ2⟩
          have := tasm_rel_vel L.I.a P Bs T pad Cf cf hS (w 0) (w 2) t' (r e) ht'' hτpad hτ.le
            hCτ2 hvis
          exact this.trans (by linarith)
      have hm := (hmass F N L.I.a F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e) (logScale N ^ 2)
        (by omega) hS le_rfl (by linarith) le_rfl hL2
        (by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * logScale N ^ 2 by linarith) hτ.le
          rw [add_sub_cancel_left]; linarith)
        hα h12 hτ2 hr hU hrU).2
      rw [add_sub_cancel_left] at hm
      have hm' := mul_le_mul_right ((measure_mono hsub).trans hm) ((N : ℝ≥0∞) ^ (1 + 2))
      refine hm'.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), hMdef]
  obtain ⟨G, hG, hGp, hrest⟩ := hcl F N L (by omega) hS hRestart ι hι hιlog
    (fun e w => tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w)
    (fun e w => tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) w) M hcond
  refine ⟨G, hG, ?_, hrest⟩
  intro w hw
  obtain ⟨O, hO, hcount⟩ := hGp w hw
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans (tcl_log_ge_one N h3)
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hCC : Ct ≤ Ct * (Cm + 1) := le_mul_of_one_le_right hCt.le (by linarith)
  refine ⟨O, hO.trans ?_, fun e z hz 𝒮 hlab hmem D hD => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hp0
    exact mul_le_mul hCC ((pow_le_pow_left₀ hlog0 hlogL m).trans (pow_le_pow_right₀ hL1 (by omega)))
      (pow_nonneg hlog0 _) (by positivity)
  · refine (hcount e z hz 𝒮 hlab hmem D hD).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (z / scRf N) ^ 2 * ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 *
        ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hτ.le)
        (sq_nonneg _)) (hfac e))
    have e1 : Ct * ((z / scRf N) ^ 2 * M e) = (Ct * Cm) * (logScale N ^ 8 * X) := by rw [hX, hMdef]; ring
    have e2 : Ct * (Cm + 1) * logScale N ^ (m + 8) * (z / scRf N) ^ 2 *
        ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))
        = (Ct * (Cm + 1) * logScale N ^ m) * (logScale N ^ 8 * X) := by rw [hX, pow_add]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hL0 _) hX0)
    calc Ct * Cm ≤ Ct * (Cm + 1) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hCt.le
      _ ≤ Ct * (Cm + 1) * logScale N ^ m :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)

end ChaosF.Proofs
