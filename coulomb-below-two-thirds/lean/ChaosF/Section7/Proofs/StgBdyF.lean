module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgBdyE
public import ChaosF.Section7.Proofs.StgBdyMass
public import ChaosF.Section7.Proofs.StgBdyC
public import ChaosF.Section7.Proofs.StgBdyA
public import ChaosF.Section7.Proofs.TclClassRef
public import ChaosF.Section7.Proofs.ArrProbeWindow

/-! # Point B4 (K2), the main statement: the case `y < z` of `stg_boundary` (Job STG, bdybrief B4)

`stg_bdy_K2`: a boundary pair with `y < z` has its fine visit in the window `[b, b + l]` (from `stg_bdy_time2`, the
velocity cap and `stg_k2_arith`), so it lies in the reference visit `k2Set` of its dyadic class `(y₀, u₀, z₀)`.
The class events have mass `N² C z₀ y₀² u₀³` (`stg_k2_class_fix`, the fibre bound with the start time fixed), and
`tcl_class_ref` (with `n = 0`) bounds each class; the union over the `O(log³)` classes is inside `tcl_class_ref`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- The mass of a K2 class with the start time fixed: `N² · pi(k2Set) ≤ C N² z₀ y₀² u₀³`, and `k2Set` is measurable. -/
theorem stg_k2_class_fix (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ)
    {F : Pred} {N : ℕ} (L : Restart N) (back : Bool) (Cm : ℝ) (hCm0 : 0 ≤ Cm)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hN : 1 ≤ N)
    (hτpad : scTau N ≤ pad / 2) (hαb : F.α ≤ L.I.b) (hbθ : L.I.b ≤ F.θ)
    (y0 u0 z0 : ℝ) (hy0 : 0 < y0) (hu0 : 0 < u0) (hz0 : 0 < z0) (hy2 : y0 ≤ 2 * z0)
    (hlτ : (22 + 6 * κ) * z0 / u0 ≤ scTau N)
    (hCm : ∀ (t₁ t₂ y u : ℝ) (w₀ : Phase), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < y → 0 < u →
      2 * y ≤ (t₂ - t₁) * (4 * u) →
      RepulsiveChaos.markLaw F.E.f (L.I.from' back)
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t (L.I.from' back) w₀).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ 2 * y ∧
          ‖(F.E.φ t (L.I.from' back) w₀).2 - (F.E.φ t (L.I.from' back) w).2‖ ≤ 4 * u} ≤
        ENNReal.ofReal (Cm * (t₂ - t₁) * y ^ 2 * u ^ 4)) :
    MeasurableSet (k2Set (F := F) κ L back y0 u0 z0) ∧
    (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      (k2Set (F := F) κ L back y0 u0 z0) ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * (Cm * (22 + 6 * κ) * z0 * y0 ^ 2 * u0 ^ 3)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl0 : 0 ≤ (22 + 6 * κ) * z0 / u0 := div_nonneg (mul_nonneg (by linarith) hz0.le) hu0.le
  have hlu' : (22 + 6 * κ) * z0 / u0 * u0 = (22 + 6 * κ) * z0 := div_mul_cancel₀ _ hu0.ne'
  have hτ : 0 < scTau N := by unfold scTau powScale; exact Real.rpow_pos_of_pos hN0 _
  have hpos := hS.env.data.pad_pos
  have hτle := hS.ok.length
  have hw : ∀ t ∈ Icc F.α (F.α + scTau N), t ∈ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (22 + 6 * κ) * z0 / u0 := ⟨_, rfl⟩
  have hl0' : 0 ≤ l := by rw [hl]; exact hl0
  have hlτ' : l ≤ scTau N := by rw [hl]; exact hlτ
  have hlu : l * u0 = (22 + 6 * κ) * z0 := by rw [hl]; exact hlu'
  obtain ⟨wa, hwa⟩ : ∃ wa : ℝ, wa = max F.α (L.I.b - l) := ⟨_, rfl⟩
  have hwa1 : F.α ≤ wa := by rw [hwa]; exact le_max_left _ _
  have hwa2 : wa + l ≤ F.α + scTau N := by
    rcases le_total F.α (L.I.b - l) with h | h
    · rw [hwa, max_eq_right h]; linarith
    · rw [hwa, max_eq_left h]; linarith
  have hgap : 2 * y0 ≤ (wa + l - wa) * (4 * u0) := by
    rw [show wa + l - wa = l by ring]
    nlinarith
  have hI : Icc wa (wa + l) ⊆ paddedWindow F.E.T pad := fun t ht =>
    hw t ⟨le_trans hwa1 ht.1, le_trans ht.2 hwa2⟩
  have hsP : L.I.from' back ∈ paddedWindow F.E.T pad :=
    hw _ ⟨hS.mem.1, le_trans hS.mem.2 (by linarith)⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsP).1
  have hmeas : MeasurableSet {w : Fin (0 + 2) → Phase | ∃ t ∈ Icc wa (wa + l),
      ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 2 * y0 ∧
      ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 1)).2‖ ≤ 4 * u0} := by
    have hvis := tcl_visit_meas hS.env.flow hsP wa (wa + l) (2 * y0) (4 * u0) hI
    have hf : Measurable (fun w : Fin (0 + 2) → Phase => (w (0 : Fin (0 + 2)), w (1 : Fin (0 + 2)))) :=
      (measurable_pi_apply (0 : Fin (0 + 2))).prodMk (measurable_pi_apply (1 : Fin (0 + 2)))
    refine (congrArg MeasurableSet ?_).mp (hvis.preimage hf)
    ext w
    rfl
  have hX : ∀ x : Phase, (RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      {y | (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        {w : Fin (0 + 2) → Phase | ∃ t ∈ Icc wa (wa + l),
          ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 2 * y0 ∧
          ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 1)).2‖ ≤ 4 * u0}} ≤
      ENNReal.ofReal (Cm * l * y0 ^ 2 * u0 ^ 4) := by
    intro x
    have hC := hCm wa (wa + l) y0 u0 x hwa1 (le_add_of_nonneg_right hl0') hwa2 hy0 hu0 hgap
    rw [show wa + l - wa = l by ring] at hC
    refine le_trans (measure_mono ?_) hC
    rintro y' ⟨t, ht, h1, h2⟩
    exact ⟨t, ht, by simpa using h1, by simpa using h2⟩
  have hfub := stg_fubini_two (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) _ _ hmeas hX
  have hNN : (N : ℝ≥0∞) ^ (0 + 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [zero_add, ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
  have hmeasK : MeasurableSet (k2Set (F := F) κ L back y0 u0 z0) := by
    unfold k2Set
    rw [← hl, ← hwa]
    exact hmeas
  have hmassK : (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      (k2Set (F := F) κ L back y0 u0 z0) ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * (Cm * (22 + 6 * κ) * z0 * y0 ^ 2 * u0 ^ 3)) := by
    unfold k2Set
    rw [← hl, ← hwa]
    rw [hNN]
    refine (mul_le_mul' le_rfl hfub).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [hl]
    apply le_of_eq
    field_simp
  exact ⟨hmeasK, hmassK⟩

set_option maxHeartbeats 800000 in
/-- **K2 (point B4, `y < z`)**: the main statement, with the bound `C N² y z y u³ D`. -/
theorem stg_bdy_K2 (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → (∃ Λl : ℝ, L.Ok F Λl) → L.I.a ∈ Icc F.α F.θ →
      L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ y ∈ Icc (scRdir N) (scRf N), ∀ u ∈ Icc (scBf N / 4) (4 * Real.log N ^ 2),
          ∀ z ∈ Icc (F.E.ε N) (scRho N), y < z → ∀ 𝒮 : Finset (Fin 2 → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧ u ≤ spd F L back Z (τ 0) (τ 1) ∧
              spd F L back Z (τ 0) (τ 1) ≤ 2 * u ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y ∧
              Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
              (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * y * z * y * u ^ 3 * D := by
  obtain ⟨Cm0, hCm0, Nm, hfib⟩ := stg_bdy_mass_fibre P hP Bs T pad Cf cf
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Cm0 * (22 + 6 * κ) * 64 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]; exact mul_nonneg (mul_nonneg hCm0.le (by linarith)) (by norm_num)
  obtain ⟨Cι, hCιdef⟩ : ∃ c : ℝ, c = 16 * ((2 * (78393 * eta) + 2) * (2 * (3 + 90000 * eta) + 2)) :=
    ⟨_, rfl⟩
  have hCι0 : 0 < Cι := by rw [hCιdef]; unfold eta; norm_num
  obtain ⟨Cc, hCc, mc, Nc, hcls⟩ := tcl_class_ref P hP Bs T pad Cf cf 0 (a + 1) (by linarith) 4 Cι 3
  obtain ⟨Ns, hs⟩ := stg_scale_facts Cf
  obtain ⟨Nw, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨Nl, hlen⟩ := stg_len_le_tau κ hκ
  refine ⟨Cc * (K + 1), mul_pos hCc (by linarith), mc,
    max (max (max Nc Ns) (max Nm Nl)) (max (max Nw 16) (⌈Cι⌉₊ + 3)), ?_⟩
  intro F N L back hN hS hLex ha1 hab hbT hTθ
  obtain ⟨Λl, hL⟩ := hLex
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNc, hNs⟩, hNm, hNl⟩, ⟨hNw, h16⟩, hNι⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hCιN : Cι ≤ (N : ℝ) := (Nat.le_ceil Cι).trans (by exact_mod_cast (show ⌈Cι⌉₊ ≤ N by omega))
  have hLh := stg_h_le L Λl hL hN1
  obtain ⟨hcap, hRτ, hRh⟩ := hs N L.I.h hNs hLh
  have hfrom := stg_from_mem L back hab
  have hαb : F.α ≤ L.I.b := le_trans ha1.1 hab
  have hbθ : L.I.b ≤ F.θ := le_trans hbT hTθ
  have hτpad : scTau N ≤ pad / 2 := (hpad F N (L.I.from' back) hNw hS).1
  have hCmfix : ∀ (t₁ t₂ y u : ℝ) (w₀ : Phase), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < y → 0 < u →
      2 * y ≤ (t₂ - t₁) * (4 * u) →
      RepulsiveChaos.markLaw F.E.f (L.I.from' back)
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t (L.I.from' back) w₀).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ 2 * y ∧
          ‖(F.E.φ t (L.I.from' back) w₀).2 - (F.E.φ t (L.I.from' back) w).2‖ ≤ 4 * u} ≤
        ENNReal.ofReal (Cm0 * (t₂ - t₁) * y ^ 2 * u ^ 4) :=
    fun t₁ t₂ y u w₀ h1 h2 h3 hy hu hr => hfib F N (L.I.from' back) t₁ t₂ y u w₀ hNm hS h1 h2 h3 hy hu hr
  have hcardeq : (Fintype.card {e : K1Idx F N // K2Valid F N e} : ℝ) ≤
      (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ)) := by
    have h1 : Fintype.card {e : K1Idx F N // K2Valid F N e} ≤ Fintype.card (K1Idx F N) :=
      Fintype.card_subtype_le _
    have h2 : Fintype.card (K1Idx F N) = k1Ky N * (k1Ku N * (shells F.E N).card) := by
      simp [K1Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [h2] at h1
    exact_mod_cast h1
  have hKy : ((k1Ky N : ℕ) : ℝ) ≤ (2 * (78393 * eta) + 2) * Real.log N :=
    tasm_dyadic_card N hN3 (78393 * eta) (by unfold eta; norm_num)
  have hKu : ((k1Ku N : ℕ) : ℝ) ≤ (2 * (3 + 90000 * eta) + 2) * Real.log N :=
    tasm_dyadic_card N hN3 (3 + 90000 * eta) (by unfold eta; norm_num)
  have hSh : ((shells F.E N).card : ℝ) ≤ 16 * Real.log N := by
    have h1 := pth_compare_card F hS.two hS.env.beta
    have h2 := tasm_logScale N hN3
    linarith [h2.2.2]
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hLN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  have hprodB : (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ)) ≤ Cι * (Real.log N) ^ 3 := by
    have hA : 0 ≤ 2 * (78393 * eta) + 2 := by unfold eta; norm_num
    have hB : 0 ≤ 2 * (3 + 90000 * eta) + 2 := by unfold eta; norm_num
    have hSh0 : (0 : ℝ) ≤ (shells F.E N).card := Nat.cast_nonneg _
    have hKu0 : (0 : ℝ) ≤ k1Ku N := Nat.cast_nonneg _
    calc (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ))
        ≤ ((2 * (78393 * eta) + 2) * Real.log N) * ((2 * (3 + 90000 * eta) + 2) * Real.log N * (16 * Real.log N)) :=
          mul_le_mul hKy (mul_le_mul hKu hSh hSh0 (mul_nonneg hB hL0)) (mul_nonneg hKu0 hSh0)
            (mul_nonneg hA hL0)
      _ = Cι * (Real.log N) ^ 3 := by rw [hCιdef]; ring
  have hcard2 : (Fintype.card {e : K1Idx F N // K2Valid F N e} : ℝ) ≤ Cι * (Real.log N) ^ 3 :=
    hcardeq.trans hprodB
  have hcard1 : (Fintype.card {e : K1Idx F N // K2Valid F N e} : ℝ) ≤ (N : ℝ) ^ 4 := by
    refine hcard2.trans ?_
    calc Cι * (Real.log N) ^ 3 ≤ Cι * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLN 3) hCι0.le
      _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hCιN (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  -- the classes and their events
  let Q : {e : K1Idx F N // K2Valid F N e} → (Fin (0 + 2) → Phase) → Prop := fun e w =>
    w ∈ k2Set (F := F) κ L back (k1Y N (e.1.1 : ℕ)) (k1U N (e.1.2.1 : ℕ)) (e.1.2.2 : ℝ)
  let M : {e : K1Idx F N // K2Valid F N e} → ℝ := fun e =>
    (N : ℝ) ^ 2 * (Cm0 * (22 + 6 * κ) * (e.1.2.2 : ℝ) * k1Y N (e.1.1 : ℕ) ^ 2 * k1U N (e.1.2.1 : ℕ) ^ 3)
  have hM : ∀ e : {e : K1Idx F N // K2Valid F N e}, MeasurableSet {w | Q e w} ∧ 0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | Q e w} ≤ ENNReal.ofReal (M e) := by
    intro e
    have hy0e : 0 < k1Y N (e.1.1 : ℕ) := by
      unfold k1Y; exact mul_pos (stg_rdir_pos N hN1) (by positivity)
    have hu0e : 0 < k1U N (e.1.2.1 : ℕ) := by
      unfold k1U; exact mul_pos (div_pos (stg_bf_pos N hN1) (by norm_num)) (by positivity)
    have hz0e : 0 < (e.1.2.2 : ℝ) := lt_of_lt_of_le (stg_eps_pos F N hN1) (stg_shell_ge F.E N _ e.1.2.2.2)
    have hu0e' : scBf N / 4 ≤ k1U N (e.1.2.1 : ℕ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ ((e.1.2.1 : ℕ) + 1) := one_le_pow₀ (by norm_num)
      unfold k1U
      exact le_mul_of_one_le_right (div_nonneg (stg_bf_pos N hN1).le (by norm_num)) h1
    have hA0 : 0 ≤ Cm0 * (22 + 6 * κ) := mul_nonneg hCm0.le (by linarith)
    obtain ⟨hmeasK, hmassK⟩ := stg_k2_class_fix P Bs T pad Cf cf κ hκ L back Cm0 hCm0.le hS hN1 hτpad hαb hbθ
      (k1Y N (e.1.1 : ℕ)) (k1U N (e.1.2.1 : ℕ)) (e.1.2.2 : ℝ) hy0e hu0e hz0e e.2.1
      (hlen N hNl _ _ hz0e e.2.2 hu0e' hu0e) hCmfix
    exact ⟨hmeasK, mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hA0 hz0e.le) (sq_nonneg _)) (pow_nonneg hu0e.le 3)), hmassK⟩
  obtain ⟨G, hG, hZG⟩ := hcls F N (L.I.from' back) hNc hS {e : K1Idx F N // K2Valid F N e}
    hcard1 hcard2 Q M hM
  refine ⟨G, hG, ?_⟩
  intro Z hZ
  obtain ⟨O, hO, hcl1⟩ := hZG Z hZ
  have hp1 := (tut_log_le_p N hN1).2
  have hCC : Cc ≤ Cc * (K + 1) := le_mul_of_one_le_right hCc.le (by linarith)
  refine ⟨O, ?_, ?_⟩
  · calc (O.card : ℝ) ≤ Cc * (Real.log N) ^ mc * likelihoodScale N := hO
      _ ≤ Cc * (K + 1) * (Real.log N) ^ mc * likelihoodScale N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (pow_nonneg hL0 _)) (by linarith)
  intro y hy u hu z hz hyz 𝒮 h𝒮 D hD
  have hy0 : 0 < y := lt_of_lt_of_le (stg_rdir_pos N hN1) hy.1
  have hz_pos : 0 < z := lt_of_lt_of_le (stg_eps_pos F N hN1) hz.1
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos (stg_bf_pos N hN1) (by norm_num)) hu.1
  obtain ⟨mi, hmi, hyl, hyu⟩ := stg_dy_index_y N hN3 y hy
  obtain ⟨mj, hmj, hul, huu⟩ := stg_dy_index_u N h16 u hu
  obtain ⟨z', hz', hz0', hzz1, hzz2, hzz3⟩ := tasm_shell F.E N hN1 z hz
  have hyy : k1Y N mi = 2 * (scRdir N * 2 ^ mi) := by unfold k1Y; ring
  have huu' : k1U N mj = 2 * (scBf N / 4 * 2 ^ mj) := by unfold k1U; ring
  have hyy1 : y ≤ k1Y N mi := hyu
  have hyy2 : k1Y N mi ≤ 2 * y := by rw [hyy]; linarith [hyl]
  have huu1 : u ≤ k1U N mj := huu
  have huu2 : k1U N mj ≤ 2 * u := by rw [huu']; linarith [hul]
  have hu0U : 0 < k1U N mj := by
    unfold k1U; exact mul_pos (div_pos (stg_bf_pos N hN1) (by norm_num)) (by positivity)
  have hvalid : K2Valid F N (⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩) := by
    refine ⟨?_, ?_⟩
    · show k1Y N mi ≤ 2 * z'
      linarith [hyy2, hyz, hzz1]
    · show z' ≤ scRho N
      exact hzz3
  have hQ : ∀ τ ∈ 𝒮, Function.Injective τ ∧
      Q ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ (fun r => Z (τ r)) := by
    intro τ hτ
    obtain ⟨hinj, -, hu1, hu2, hpr, hFine⟩ := h𝒮 τ hτ
    obtain ⟨hne, hB2, t₂, ht₂, hf⟩ := hFine
    obtain ⟨t₁, ht₁, ht12, hrel⟩ := stg_bdy_time2 L back Z P Bs T pad Cf cf κ y z u hS hκ.le hz_pos.le hy0
      hy.1 ha1 hab hfrom.1 hfrom.2 hbT hTθ hL.len hcap hRτ hRh hu.1 (τ 0) (τ 1) hu1 hu2 hpr t₂ ht₂ hf
    have ht1' : t₁ ∈ Icc F.α F.θ := ⟨le_trans ha1.1 ht₁.1, le_trans ht₁.2 (le_trans hbT hTθ)⟩
    have hv := cap_rel_vel_bound (L.I.from' back) Z P Bs T pad Cf cf hS (τ 0) (τ 1) t₁ ht1'
    have huu1' : u ≤ k1U N mj := huu1
    have hvel : ‖(F.rel (L.I.from' back) Z (τ 0) (τ 1) t₁).2‖ ≤ 4 * k1U N mj := by
      have hs2 : ‖(F.rel (L.I.from' back) Z (τ 0) (τ 1) F.α).2‖ ≤ 2 * u := hu2
      have htri := norm_add_le ((F.rel (L.I.from' back) Z (τ 0) (τ 1) t₁).2 -
        (F.rel (L.I.from' back) Z (τ 0) (τ 1) F.α).2) ((F.rel (L.I.from' back) Z (τ 0) (τ 1) F.α).2)
      rw [sub_add_cancel] at htri
      linarith [hv, hcap, hu.1, huu1', hs2]
    have hr1 : ‖(F.E.φ t₁ (L.I.from' back) (Z (τ 0))).1 - (F.E.φ t₁ (L.I.from' back) (Z (τ 1))).1‖
        ≤ 2 * k1Y N mi := by
      have h := hrel
      rw [stg_rel_phi, Prod.fst_sub] at h
      linarith [hyy1]
    have hr2 : ‖(F.E.φ t₁ (L.I.from' back) (Z (τ 0))).2 - (F.E.φ t₁ (L.I.from' back) (Z (τ 1))).2‖
        ≤ 4 * k1U N mj := by
      have h := hvel
      rw [stg_rel_phi, Prod.snd_sub] at h
      exact h
    have hl_arith : (11 * y + 3 * κ * z) / u ≤ (22 + 6 * κ) * z' / k1U N mj :=
      stg_k2_arith κ y z z' u (k1U N mj) hκ hy0 hyz hzz1 hu0 huu1 huu2 hu0U
    have hwlo : max F.α (L.I.b - (22 + 6 * κ) * z' / k1U N mj) ≤ t₁ :=
      max_le ht1'.1 (by linarith [ht12, hl_arith, ht₂.1])
    have hwhi : t₁ ≤ max F.α (L.I.b - (22 + 6 * κ) * z' / k1U N mj) + (22 + 6 * κ) * z' / k1U N mj := by
      rcases le_total F.α (L.I.b - (22 + 6 * κ) * z' / k1U N mj) with h | h
      · rw [max_eq_right h]; linarith [ht₁.2]
      · rw [max_eq_left h]; linarith [ht₁.2]
    exact ⟨hinj, ⟨t₁, ⟨hwlo, hwhi⟩, hr1, hr2⟩⟩
  have hcount := hcl1 ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ 𝒮
    (fun τ hτ i => (h𝒮 τ hτ).2.1 i) (fun τ hτ => hQ τ hτ) D hD
  have hpoly : z' * k1Y N mi ^ 2 * k1U N mj ^ 3 ≤ 64 * (y * z * y * u ^ 3) := by
    have hA : k1Y N mi ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ (by linarith) hyy2 2
    have hB : k1U N mj ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ hu0U.le huu2 3
    have h1 : z' * k1Y N mi ^ 2 * k1U N mj ^ 3 ≤ (2 * z) * (2 * y) ^ 2 * (2 * u) ^ 3 :=
      mul_le_mul (mul_le_mul hzz2 hA (sq_nonneg _) (by linarith)) hB (pow_nonneg hu0U.le 3)
        (mul_nonneg (by linarith) (sq_nonneg _))
    calc z' * k1Y N mi ^ 2 * k1U N mj ^ 3 ≤ (2 * z) * (2 * y) ^ 2 * (2 * u) ^ 3 := h1
      _ = 64 * (y * z * y * u ^ 3) := by ring
  have hcoef : 0 ≤ Cc * ((N : ℝ) ^ 2 * (Cm0 * (22 + 6 * κ))) :=
    mul_nonneg hCc.le (mul_nonneg (sq_nonneg _) (mul_nonneg hCm0.le (by linarith)))
  have hXnn : 0 ≤ (N : ℝ) ^ 2 * y * z * y * u ^ 3 * (D : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hy0.le) hz_pos.le) hy0.le)
      (pow_nonneg hu0.le 3)) (Nat.cast_nonneg _)
  have hmain : Cc * M ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ * D ≤
      Cc * K * ((N : ℝ) ^ 2 * y * z * y * u ^ 3 * D) := by
    calc Cc * M ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ * D
        = (Cc * ((N : ℝ) ^ 2 * (Cm0 * (22 + 6 * κ)))) * (z' * k1Y N mi ^ 2 * k1U N mj ^ 3) * D := by
          show Cc * ((N : ℝ) ^ 2 * (Cm0 * (22 + 6 * κ) * (z' : ℝ) * k1Y N mi ^ 2 * k1U N mj ^ 3)) * D = _
          ring
      _ ≤ (Cc * ((N : ℝ) ^ 2 * (Cm0 * (22 + 6 * κ)))) * (64 * (y * z * y * u ^ 3)) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hcoef) (Nat.cast_nonneg _)
      _ = Cc * K * ((N : ℝ) ^ 2 * y * z * y * u ^ 3 * D) := by rw [hKdef]; ring
  have e3 : Cc * (K + 1) * (N : ℝ) ^ 2 * y * z * y * u ^ 3 * D =
      Cc * K * ((N : ℝ) ^ 2 * y * z * y * u ^ 3 * D) + Cc * ((N : ℝ) ^ 2 * y * z * y * u ^ 3 * D) := by
    ring
  linarith [mul_nonneg hCc.le hXnn, hcount, hmain, e3]

end ChaosF.Proofs
