module

public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.TasmBase

/-! # Pairs with a predictor distance above `R`: geometry and mass of the event "a later visit within `20 R`". -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The event of a pair with launch relative speed `≤ U` and a visit within `ρ` in `[t₁, t₂]`. -/
def stg_farQ {N : ℕ} (F : Pred) (s t₁ t₂ ρ U : ℝ) (_ : ℕ := N) (w : Fin (0 + 2) → Phase) : Prop :=
  ‖(w 0).2 - (w 1).2‖ ≤ U ∧ ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ ρ

theorem stg_farQ_meas {T pad : ℝ} {F : Pred} {N : ℕ} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (t₁ t₂ ρ U : ℝ) (hI : Icc t₁ t₂ ⊆ paddedWindow T pad) :
    MeasurableSet {w : Fin (0 + 2) → Phase | stg_farQ (N := N) F s t₁ t₂ ρ U N w} := by
  have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc t₁ t₂,
      ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ ρ ∧ ‖(F.E.φ t s x.1).2 - (F.E.φ t s x.2).2‖ ≤ n} := fun n =>
    tcl_visit_meas hφ hs t₁ t₂ ρ n hI
  have h02 : Measurable (fun w : Fin (0 + 2) → Phase => (w 0, w 1)) :=
    (measurable_pi_apply (0 : Fin (0 + 2))).prodMk (measurable_pi_apply (1 : Fin (0 + 2)))
  have hV : MeasurableSet {w : Fin (0 + 2) → Phase | ‖(w 0).2 - (w 1).2‖ ≤ U} :=
    measurableSet_le ((measurable_pi_apply (0 : Fin (0 + 2))).snd.sub
      (measurable_pi_apply (1 : Fin (0 + 2))).snd).norm measurable_const
  have hvis : MeasurableSet {w : Fin (0 + 2) → Phase | ∃ t ∈ Icc t₁ t₂,
      ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 1)).1‖ ≤ ρ} := by
    refine (congrArg MeasurableSet ?_).mp ((MeasurableSet.iUnion hm).preimage h02)
    ext w
    simp only [Set.preimage_iUnion, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, h1, -⟩
      exact ⟨t, ht, h1⟩
    · rintro ⟨t, ht, h1⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖(F.E.φ t s (w 0)).2 - (F.E.φ t s (w 1)).2‖
      exact ⟨n, t, ht, h1, hn⟩
  exact hV.inter hvis

/-- A pair of marks: a bound for every fibre gives a bound for the pair. -/
theorem stg_fin_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Ω → Prop) (D : ℝ≥0∞) (hm : MeasurableSet {w : Fin (0 + 2) → Ω | p (w 0) (w 1)})
    (h : ∀ x, μ {y | p x y} ≤ D) :
    (Measure.pi fun _ : Fin (0 + 2) => μ) {w | p (w 0) (w 1)} ≤ D := by
  change (Measure.pi fun _ : Fin 2 => μ) {w : Fin 2 → Ω | p (w 0) (w 1)} ≤ D
  have hm' : MeasurableSet {w : Fin 2 → Ω | p (w 0) (w 1)} := hm
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Ω)
  have he := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  let A : Set (Ω × Ω) := {z | p z.1 z.2}
  have hA' : e ⁻¹' A = {w : Fin 2 → Ω | p (w 0) (w 1)} := rfl
  have hA : MeasurableSet A := (e.measurableSet_preimage).1 (by rw [hA']; exact hm')
  rw [← hA', he.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂μ ≤ ∫⁻ _, D ∂μ := lintegral_mono fun x => h x
    _ = D := by rw [lintegral_const, measure_univ, mul_one]

/-- A shift of the second mark by `3 R` in position moves the pair by at most `12 R`. -/
theorem stg_shift3 {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (w w' : Phase) (ξ : Pos)
    (hξ : ‖ξ‖ ≤ 3) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖(F.E.φ t s w).1 - (F.E.φ t s (w'.1 + scRf N • ξ, w'.2)).1‖ ≤
      ‖(F.E.φ t s w).1 - (F.E.φ t s w').1‖ + 12 * scRf N := by
  have h2 : 1 < N := h.two
  obtain ⟨i0, hi0⟩ : ∃ i : Fin N, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i : Fin N, i.val = 1 := ⟨⟨1, h2⟩, rfl⟩
  have h01 : i0 ≠ i1 := fun e => by
    have := congrArg Fin.val e
    omega
  obtain ⟨Zx, hZx⟩ : ∃ Zx : Pos → Config N, Zx = fun x k => if k = i1 then (x, w'.2) else w := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Fin N → Pos, η = fun k => if k = i1 then -((3 : ℝ)⁻¹ • ξ) else 0 := ⟨_, rfl⟩
  have hηb : ∀ k, ‖η k‖ ≤ 1 := by
    intro k
    rw [hη]
    dsimp only
    split_ifs
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹)]
      linarith
    · simp
  have hsh : ∀ x : Pos, shift (Zx x) η = Zx (x + scRf N • ((3 : ℝ)⁻¹ • ξ)) := by
    intro x
    funext k
    rw [hZx, hη]
    unfold shift
    dsimp only
    split_ifs with hk
    · rw [smul_neg, sub_neg_eq_add]
    · rw [smul_zero, sub_zero]
  have hstep : ∀ x : Pos, ‖(F.E.φ t s w).1 - (F.E.φ t s (x + scRf N • ((3 : ℝ)⁻¹ • ξ), w'.2)).1‖ ≤
      ‖(F.E.φ t s w).1 - (F.E.φ t s (x, w'.2)).1‖ + 4 * scRf N := by
    intro x
    have hb := nc_shift_bound s P Bs T pad Cf cf h hexp (Zx x) η hηb i0 i1 t ht
    rw [hsh] at hb
    have hr : ∀ y : Pos, (F.rel s (Zx y) i0 i1 t).1 = (F.E.φ t s w).1 - (F.E.φ t s (y, w'.2)).1 := by
      intro y
      change (F.E.φ t s (Zx y i0)).1 - (F.E.φ t s (Zx y i1)).1 = _
      rw [hZx]
      dsimp only
      rw [ite_eq_right h01, ite_eq_left rfl]
    have h1 := (norm_fst_le _).trans hb
    rw [Prod.fst_sub, hr, hr] at h1
    have h2 := norm_le_norm_add_norm_sub' ((F.E.φ t s w).1 -
      (F.E.φ t s (x + scRf N • ((3 : ℝ)⁻¹ • ξ), w'.2)).1) ((F.E.φ t s w).1 - (F.E.φ t s (x, w'.2)).1)
    linarith
  have e : w'.1 + scRf N • ξ = ((w'.1 + scRf N • ((3 : ℝ)⁻¹ • ξ)) + scRf N • ((3 : ℝ)⁻¹ • ξ)) +
      scRf N • ((3 : ℝ)⁻¹ • ξ) := by
    rw [add_assoc, add_assoc, ← smul_add, ← smul_add, ← add_smul, ← add_smul]
    norm_num
  rw [e]
  have h1 := hstep w'.1
  have h2 := hstep (w'.1 + scRf N • ((3 : ℝ)⁻¹ • ξ))
  have h3 := hstep (w'.1 + scRf N • ((3 : ℝ)⁻¹ • ξ) + scRf N • ((3 : ℝ)⁻¹ • ξ))
  have e0 : ((w'.1, w'.2) : Phase) = w' := rfl
  rw [e0] at h1
  linarith

/-- The visit of a fine pair with `r ≥ R` comes within the time `100 y / u` after the end of the step. -/
theorem stg_far_time {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ y u : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hτpad : scTau N ≤ pad / 2) (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N)
    (hsm : 32 * Cf * scTau N ≤ scBf N) (i j : Fin N) (hu : scBf N / 4 ≤ u)
    (hv : u / 2 ≤ ‖(Z i).2 - (Z j).2‖) (hy : scRf N ≤ y) (hpr : L.I.pr F.E back (Z i) (Z j) ≤ y)
    (hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) :
    ∃ t ∈ Icc L.I.b F.θ, t ≤ L.I.b + 100 * y / u ∧
      ‖(F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1‖ ≤ 20 * scRf N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hy0 : 0 < y := hR.trans_le hy
  have hab := hL.order
  have hsb : L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [le_rfl, hL.order]
  -- the fine visit
  obtain ⟨-, -, t, ht, hfy⟩ := hf
  have hrad : κ * z ≤ scRf N := (mul_le_mul_of_nonneg_left hzρ hκ).trans hκρ
  have ht' : t ∈ Icc (L.I.from' back) F.θ := ⟨hsb.trans ht.1, ht.2.trans hL.stop⟩
  have herr := (cap_pred_rel_errors (L.I.from' back) Z P Bs T pad Cf cf hS i j t ht').1
  have hx2 : ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20 * scRf N := by
    have htri := norm_sub_le (F.dz (L.I.from' back) Z i j t).1
      ((F.dz (L.I.from' back) Z i j t).1 - (F.rel (L.I.from' back) Z i j t).1)
    rw [sub_sub_cancel] at htri
    have hyt : ‖(F.dz (L.I.from' back) Z i j t).1‖ ≤ scRf N := by
      have := hfy.trans hrad
      unfold ypos at this
      exact this
    linarith
  have hx2' : ‖(F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1‖ ≤ 20 * scRf N := hx2
  refine ⟨t, ⟨ht.1, ht'.2⟩, ?_, hx2'⟩
  -- the visit during the step
  obtain ⟨v, ⟨t₀, ht₀, rfl⟩, hv0⟩ := Real.lt_sInf_add_pos
    (s := (fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z i)).1 - (L.I.path F.E back u (Z j)).1‖) ''
      Icc L.I.a L.I.b) ((nonempty_Icc.2 hab).image _) hy0
  have hx1 : ‖(F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1‖ ≤ 2 * y := by
    have h1 : max (F.E.ε N) ‖(L.I.path F.E back t₀ (Z i)).1 - (L.I.path F.E back t₀ (Z j)).1‖ <
        L.I.pr F.E back (Z i) (Z j) + y := hv0
    have h2 := (le_max_right _ _).trans_lt h1
    unfold Step.path at h2
    linarith
  -- straightness
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ hu => ⟨hu.1, by linarith [hu.2, hS.ok.length]⟩
  have ht₀' : t₀ ∈ Icc F.α F.θ := ⟨hL.start.trans ht₀.1, ht₀.2.trans (hL.suffix.trans hL.stop)⟩
  have htα : t ∈ Icc F.α F.θ := ⟨(hL.start.trans hab).trans ht.1, ht'.2⟩
  have htt : t₀ ≤ t := ht₀.2.trans ht.1
  obtain ⟨Δv, hΔv⟩ : ∃ d : Pos, d = (Z i).2 - (Z j).2 := ⟨_, rfl⟩
  have hsw : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hd : ∀ w : ℝ, w ∈ Icc F.α F.θ → HasDerivAt (fun q => (F.E.φ q (L.I.from' back) (Z i)).1 -
      (F.E.φ q (L.I.from' back) (Z j)).1 - q • Δv)
      ((F.E.φ w (L.I.from' back) (Z i)).2 - (F.E.φ w (L.I.from' back) (Z j)).2 - Δv) w := by
    intro w hw
    have hp := hS.env.data.pad_pos
    have hww : w ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [hS.ok.start, hw.1], by linarith [hS.ok.stop, hw.2]⟩
    have h1 := fun q : Phase => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w
      (hS.env.flow.deriv (L.I.from' back) hsw w hww q)
    have h2 : HasDerivAt (fun q : ℝ => q • Δv) Δv w := by
      simpa using (hasDerivAt_id w).smul_const Δv
    exact ((h1 (Z i)).sub (h1 (Z j))).sub h2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun q => (F.E.φ q (L.I.from' back) (Z i)).1 - (F.E.φ q (L.I.from' back) (Z j)).1 - q • Δv)
    (s := Icc F.α F.θ) (C := 2 * (Cf * scTau N)) (fun w hw => (hd w hw).hasDerivWithinAt)
    (fun w hw => by
      rw [hΔv]
      exact stg_pair_motion F _ P Bs T pad Cf cf hS hτpad (Z i) (Z j) w (hwin hw))
    (convex_Icc _ _) ht₀' htα
  have hlow : (t - t₀) * ‖Δv‖ ≤ 20 * scRf N + 2 * y + 2 * (Cf * scTau N) * (t - t₀) := by
    have e : (t - t₀) • Δv = ((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1) -
        ((F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1) -
        (((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1 - t • Δv) -
         ((F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1 - t₀ • Δv)) := by
      rw [sub_smul]; abel
    have hn : ‖(t - t₀) • Δv‖ = (t - t₀) * ‖Δv‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 htt)]
    rw [← hn, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx2' hx1)) ?_)
    refine hmv.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 htt)]
  have h4 : 2 * (Cf * scTau N) ≤ u / 2 := by linarith
  have h5 : (t - t₀) * (u / 2) ≤ (t - t₀) * ‖Δv‖ :=
    mul_le_mul_of_nonneg_left (hΔv ▸ hv) (sub_nonneg.2 htt)
  have h6 : 2 * (Cf * scTau N) * (t - t₀) ≤ u / 4 * (t - t₀) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 htt)
    linarith
  have h7 : (t - t₀) * u ≤ 100 * y := by
    nlinarith
  have h8 : t - t₀ ≤ 100 * y / u := (le_div_iff₀ hu0).2 h7
  linarith [ht₀.2]

end ChaosF.Proofs
