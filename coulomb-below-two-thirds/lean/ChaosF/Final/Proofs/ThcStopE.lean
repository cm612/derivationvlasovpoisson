module

public import ChaosF.Final.Proofs.ThcStopD
public import ChaosF.Final.Proofs.ThcChain
public import ChaosF.Final.Proofs.ThcSpeed
public import ChaosF.Final.Proofs.ThbSkel
public import ChaosF.Section4.Proofs.TestedProb

/-! # Stop removal, part E: the likelihood bad event without a stopping time (`thc_` prefix).

The probability bound of `likelihoodBad` for a thermal datum, obtained from the deterministic argument `thc_det` on
the complement of four exceptional events (time-zero tails, the mesh event, the work event) and the null set of
initial data off `goodInitial`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open ChaosF.Proofs ChaosF.BarrierProofs
open scoped ENNReal

/-- The one-particle slices of a thermal datum in the padded window are continuous. -/
lemma thc_slice_cont {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  exact h.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)

/-- The product law at a time of the padded window is a probability measure. -/
lemma thc_prod_prob {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (N : ℕ) : IsProbabilityMeasure (productLaw f t N) :=
  fin_prod_prob ⟨(thc_slice_cont hf ht).measurable, hf.positive t ht, (hf.probability t ht).1,
    (hf.probability t ht).2⟩ N

/-- The initial data off `goodInitial` form a null set for the product law. -/
lemma thc_null0 {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 := by
  have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hnr _
  have hK := tested_core_flowKernel ζ hζ hε
  have hflow := bf_flow_general (coreForce ζ (coreRadius β N)) hK N hN
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad :=
    ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hμ : productLaw f 0 N ≪ (volume : Measure (Config N)) := by
    rw [show productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i)))
      from CoulombCutoff.initialLaw_eq_withDensity (thc_slice_cont hf hmem0).measurable]
    exact withDensity_absolutelyContinuous _ _
  exact hμ hflow.2.1

/-- A union of two events with the bounds `ofReal a` and `ofReal b`. -/
lemma thc_union2_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (A B : Set X) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) :
    μ (A ∪ B) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le A B).trans (add_le_add hA hB)

/-- The mesh bad set at one time: the three exceptional events each have probability `≤ exp(-(B+4)p)`. -/
lemma thc_mesh_bad {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (β : ℝ) {N : ℕ} (B V Ca : ℝ)
    (hL : ∀ s ∈ Icc (0:ℝ) T, (productLaw f s N {Y : Config N |
        thb_B ζ (coreRadius β N) f s Y < -likelihoodScale N}).toReal ≤
          Real.exp (-((B + 4) * likelihoodScale N)))
    (hU : ∀ s ∈ Icc (0:ℝ) T, (productLaw f s N {Y : Config N |
        Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f s Y}).toReal ≤
          Real.exp (-((B + 4) * likelihoodScale N)))
    (hS : ∀ s ∈ Icc (0:ℝ) T, productLaw f s N {Y : Config N | V < thc_meanspeed Y} ≤
          ENNReal.ofReal (Real.exp (-((B + 4) * likelihoodScale N)))) :
    ∀ s ∈ Icc (0:ℝ) T, productLaw f s N {Y : Config N |
        thb_B ζ (coreRadius β N) f s Y < -likelihoodScale N ∨
        Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f s Y ∨ V < thc_meanspeed Y} ≤
      ENNReal.ofReal (3 * Real.exp (-((B + 4) * likelihoodScale N))) := by
  intro s hs
  have hmem : s ∈ paddedWindow T pad :=
    ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have := thc_prod_prob hf hmem N
  have he : 0 ≤ Real.exp (-((B + 4) * likelihoodScale N)) := (Real.exp_pos _).le
  have hP := thc_ennreal_le (productLaw f s N) _ he (hL s hs)
  have hQ := thc_ennreal_le (productLaw f s N) _ he (hU s hs)
  have hR := hS s hs
  have h1 := thc_union2_le (productLaw f s N) _ _ he he hQ hR
  have h2 := thc_union2_le (productLaw f s N) _ _ he (add_nonneg he he) hP h1
  rw [Set.setOf_or, Set.setOf_or]
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- Large `N` make the scale `likelihoodScale N` large. -/
lemma thc_scale_large (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ likelihoodScale N := by
  have hy : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht.eventually_ge_atTop K)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

/-- Four nonnegative terms, as one `ofReal`. -/
lemma thc_ofReal_sum4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d =
      ENNReal.ofReal (a + b + c + d) := by
  rw [ENNReal.ofReal_add (by linarith) hd, ENNReal.ofReal_add (by linarith) hc, ENNReal.ofReal_add ha hb]

/-- The constants of the main argument (in the order of `thc_stop_removed`) and the bound of
`likelihoodBad` without a stopping time. -/
theorem thc_stop_removed (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (γ T pad C c : ℝ) (hγ : 0 < γ) (hT : 0 < T)
    (hpad : 0 < pad) (hC : 0 < C) (hc : 0 < c) (hW : ThcWork ζ γ T pad C c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∃ N₁ : ℕ, ∀ β, BetaRange β → ∀ f, ThermalData γ T pad C c f →
      ∀ N, N₁ ≤ N → 2 ≤ N → productLaw f 0 N (likelihoodBad ζ β T C' f) ≤
        ENNReal.ofReal (Real.exp (-c' * likelihoodScale N)) := by
  obtain ⟨B₀, hB₀, hchain⟩ := thc_M_chain (γ := γ) (T := T) (pad := pad) (c := c) hC ζ hζ
  obtain ⟨V, hV, hspeed⟩ := thc_speed_tail γ T pad C c hC hc
  obtain ⟨Ca0, Nu0, hu0⟩ := thb_upper_tail (T := T) (pad := pad) (C := C) (c := c) hζ 2 (by norm_num)
  obtain ⟨Nl0, hl0⟩ := thb_lower_tail (T := T) (pad := pad) (C := C) (c := c) hζ 2 (by norm_num)
  obtain ⟨C₂, hC₂, hWk⟩ := hW
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 1 + B₀ * (V + 2) * T + |γ| * (|Ca0| + 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = thc_gronD K₁ C₂ γ T := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * |D| + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBdef]; positivity
  have hBD : 2 * thc_gronD K₁ C₂ γ T < B := by
    rw [← hD, hBdef]; linarith [le_abs_self D]
  obtain ⟨Ca, Nu, hu⟩ := thb_upper_tail (T := T) (pad := pad) (C := C) (c := c) hζ (B + 4) (by linarith)
  obtain ⟨Nl, hl⟩ := thb_lower_tail (T := T) (pad := pad) (C := C) (c := c) hζ (B + 4) (by linarith)
  obtain ⟨Nv, hv⟩ := hspeed (B + 4) (by linarith)
  obtain ⟨c₁, hc₁, Nw, hw⟩ := hWk B hB
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 2 * (|D| + |γ| * ((|Ca| + 1) / 2)) := ⟨_, rfl⟩
  have hC'pos : 0 < C' := by
    rw [hC']
    have h1 : 0 < |γ| := abs_pos.2 hγ.ne'
    have h2 : 0 < (|Ca| + 1) / 2 := by positivity
    have := abs_nonneg D
    have := mul_pos h1 h2
    linarith
  have hc'pos : 0 < min c₁ 2 / 2 := div_pos (lt_min hc₁ (by norm_num)) (by norm_num)
  obtain ⟨Npoly, hpoly⟩ := thc_poly_paid 11 1 one_pos
  obtain ⟨Nsz, hsz⟩ := thc_scale_large (2 * Real.log 6 / min c₁ 2)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = V + 1 + (1 + (8 / c ^ 2) * thc_K0 C c) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have hK0 : 0 ≤ thc_K0 C c :=
      mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have h8 : 0 ≤ 8 / c ^ 2 := by positivity
    have := mul_nonneg h8 hK0
    rw [hMdef]
    linarith [hV]
  obtain ⟨Nm, hNm⟩ : ∃ n : ℕ, n = ⌈8 * M⌉₊ := ⟨_, rfl⟩
  obtain ⟨Nt, hNt⟩ : ∃ n : ℕ, n = ⌈T + 1⌉₊ := ⟨_, rfl⟩
  refine ⟨C', min c₁ 2 / 2, hC'pos, hc'pos,
    Nu0 + Nl0 + Nu + Nl + Nv + Nw + Npoly + Nsz + Nm + Nt + 2, ?_⟩
  intro β hβ f hf N hN hN2
  have hNu0 : Nu0 ≤ N := by omega
  have hNl0 : Nl0 ≤ N := by omega
  have hNu : Nu ≤ N := by omega
  have hNl : Nl ≤ N := by omega
  have hNv : Nv ≤ N := by omega
  have hNw : Nw ≤ N := by omega
  have hNpoly : Npoly ≤ N := by omega
  have hNsz : Nsz ≤ N := by omega
  have hNm' : Nm ≤ N := by omega
  have hNt' : Nt ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hpw0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT.le⟩
  have := thc_prod_prob hf hpw0 N
  -- time zero
  have b0a := thc_ennreal_le (productLaw f 0 N) _ (Real.exp_pos _).le
    (hl0 f hf.toDensData N hNl0 β hβ 0 hT0)
  have b0b := thc_ennreal_le (productLaw f 0 N) _ (Real.exp_pos _).le
    (hu0 f hf.toDensData N hNu0 β hβ 0 hT0)
  -- mesh
  set A : ℝ → Set (Config N) := fun s => {Y : Config N | thb_B ζ (coreRadius β N) f s Y < -likelihoodScale N ∨
    Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f s Y ∨ V < thc_meanspeed Y} with hA
  have hbad : ∀ s ∈ Icc (0 : ℝ) T, productLaw f s N (A s) ≤
      ENNReal.ofReal (3 * Real.exp (-((B + 4) * likelihoodScale N))) :=
    thc_mesh_bad hf β B V Ca (fun s hs => hl f hf.toDensData N hNl β hβ s hs)
      (fun s hs => hu f hf.toDensData N hNu β hβ s hs) (fun s hs => hv f hf N hNv s hs)
  have b1 := thc_mesh_union (β := β) hf hζ hN1 B hB A hbad
  have hNT : T + 1 ≤ (N : ℝ) := by
    have h1 : ((⌈T + 1⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (show ⌈T + 1⌉₊ ≤ N by omega)
    exact (Nat.le_ceil (T + 1)).trans h1
  have hcard := thc_card_le hT.le hN1 hNT
  have hpolyN := hpoly N hNpoly
  rw [one_mul] at hpolyN
  have hexp : Real.exp (likelihoodScale N) * Real.exp (-(4 * likelihoodScale N)) =
      Real.exp (-(3 * likelihoodScale N)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcardle : ((thc_mesh T N).card : ℝ) ≤ Real.exp (likelihoodScale N) := hcard.trans hpolyN
  have hb1 : ((thc_mesh T N).card : ℝ) * (3 * Real.exp (-(4 * likelihoodScale N))) ≤
      3 * Real.exp (-(3 * likelihoodScale N)) := by
    have h3 : 0 ≤ 3 * Real.exp (-(4 * likelihoodScale N)) := by positivity
    calc _ ≤ Real.exp (likelihoodScale N) * (3 * Real.exp (-(4 * likelihoodScale N))) :=
          mul_le_mul_of_nonneg_right hcardle h3
      _ = 3 * Real.exp (-(3 * likelihoodScale N)) := by rw [← hexp]; ring
  have b1' := b1.trans (ENNReal.ofReal_le_ofReal hb1)
  -- work
  have b2 := hw β hβ f hf N hNw hN2
  rw [neg_mul] at b2
  -- null set
  have b3 := thc_null0 hf hζ β hN1
  -- the exceptional sets
  set E0a : Set (Config N) := {Z : Config N | thb_B ζ (coreRadius β N) f 0 Z < -likelihoodScale N} with hE0a
  set E0b : Set (Config N) := {Z : Config N | Ca0 * likelihoodScale N < thb_B ζ (coreRadius β N) f 0 Z} with hE0b
  set E1 : Set (Config N) := {Z₀ : Config N | ∃ s ∈ thc_mesh T N,
      s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} with hE1
  set E2 : Set (Config N) := {Z₀ : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T
      (B * likelihoodScale N) Z₀),
      likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t,
          (likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
        |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} with hE2
  have hsub : likelihoodBad ζ β T C' f ⊆ E0a ∪ E0b ∪ E1 ∪ E2 ∪ (ChaosF.goodInitial ζ β)ᶜ := by
    intro Z hZ
    by_contra hnot
    have hG : Z ∈ ChaosF.goodInitial ζ β := by
      by_contra hG
      exact hnot (Or.inr hG)
    have hnE0a : Z ∉ E0a := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hnE0b : Z ∉ E0b := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnE1 : Z ∉ E1 := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have hnE2 : Z ∉ E2 := fun h => hnot (Or.inl (Or.inr h))
    have h0a : ¬ (thb_B ζ (coreRadius β N) f 0 Z < -likelihoodScale N) := hnE0a
    have h0b : ¬ (Ca0 * likelihoodScale N < thb_B ζ (coreRadius β N) f 0 Z) := hnE0b
    have hmesh : ∀ s ∈ thc_mesh T N,
        s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z →
          General.flow (coreForce ζ (coreRadius β N)) s Z ∉ {Y : Config N |
            thb_B ζ (coreRadius β N) f s Y < -likelihoodScale N ∨
            Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f s Y ∨ V < thc_meanspeed Y} :=
      fun s hs hle hmem => hnE1 ⟨s, hs, hle, hmem⟩
    have hwork : ∀ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z),
        |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z)| ≤
          likelihoodScale N + C₂ * ∫ u in (0:ℝ)..t,
            (likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) := by
      intro t ht
      have h2 : ¬ (likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t,
          (likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z))) <
          |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z)|) :=
        fun hlt => hnE2 ⟨t, ht, hlt⟩
      have hcomm : (∫ u in (0:ℝ)..t, (likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z))) =
          ∫ u in (0:ℝ)..t, (likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) :=
        thc_int_max_comm (fun u => General.likelihood (coreForce ζ (coreRadius β N)) f u Z) (likelihoodScale N) t
      rw [← hcomm]
      exact not_lt.1 h2
    have hNMn : ⌈8 * M⌉₊ ≤ N := by omega
    have hNM : 8 * M ≤ (N : ℝ) := by
      have h1 : ((⌈8 * M⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hNMn
      exact (Nat.le_ceil (8 * M)).trans h1
    obtain ⟨t, ht, hlt⟩ := hZ
    have hbs : 8 * (N : ℝ) ^ 3 * (V + 1 + (1 + (8 / c ^ 2) * thc_K0 C c)) * thc_d N ≤ 1 := by
      rw [← hMdef]; exact thc_hbs_small hN2 hM0 hNM
    have hbound := thc_det hf hζ hβ hN2 Z hG B Ca Ca0 V C₂ B₀ K₁ hB hγ hC₂ hB₀.le hV.le hK₁ hBD
      (fun t ht => hchain β hβ f hf N hN2 Z hG t ht) ⟨not_lt.1 h0a, not_lt.1 h0b⟩ hmesh hwork
      (thc_hsp_small hN2) hbs
    rw [← hD, ← hC'] at hbound
    have hlt' : C' * likelihoodScale N < |General.likelihood (coreForce ζ (coreRadius β N)) f t Z| := hlt
    have := hbound.2 t ht
    linarith
  have hU5 : productLaw f 0 N (E0a ∪ E0b ∪ E1 ∪ E2 ∪ (ChaosF.goodInitial ζ β)ᶜ) ≤
      productLaw f 0 N E0a + productLaw f 0 N E0b + productLaw f 0 N E1 + productLaw f 0 N E2 +
        productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ := by
    refine (measure_union_le _ _).trans ?_
    gcongr
    refine (measure_union_le _ _).trans ?_
    gcongr
    refine (measure_union_le _ _).trans ?_
    gcongr
    exact measure_union_le _ _
  have hfin : productLaw f 0 N E0a + productLaw f 0 N E0b + productLaw f 0 N E1 + productLaw f 0 N E2 +
      productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(min c₁ 2 / 2 * likelihoodScale N))) := by
    rw [b3, add_zero]
    have hK := hsz N hNsz
    calc _ ≤ ENNReal.ofReal (Real.exp (-(2 * likelihoodScale N))) +
          ENNReal.ofReal (Real.exp (-(2 * likelihoodScale N))) +
          ENNReal.ofReal (3 * Real.exp (-(3 * likelihoodScale N))) +
          ENNReal.ofReal (Real.exp (-(c₁ * likelihoodScale N))) :=
          add_le_add (add_le_add (add_le_add b0a b0b) b1') b2
      _ = ENNReal.ofReal (Real.exp (-(2 * likelihoodScale N)) + Real.exp (-(2 * likelihoodScale N)) +
            3 * Real.exp (-(3 * likelihoodScale N)) + Real.exp (-(c₁ * likelihoodScale N))) :=
          thc_ofReal_sum4 (Real.exp_pos _).le (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (Real.exp (-(min c₁ 2 / 2 * likelihoodScale N))) :=
          ENNReal.ofReal_le_ofReal (by linarith [thc_tail_sum (likelihoodScale N) c₁ hp0 hc₁ hK])
  rw [neg_mul]
  calc productLaw f 0 N (likelihoodBad ζ β T C' f)
      ≤ productLaw f 0 N (E0a ∪ E0b ∪ E1 ∪ E2 ∪ (ChaosF.goodInitial ζ β)ᶜ) := measure_mono hsub
    _ ≤ _ := hU5.trans hfin
/-- The main conclusion for a thermal datum, from the score-sum work bound `ThcWork` alone. -/
theorem thc_main_of_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C c : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C) (hc : 0 < c) (hW : ThcWork ζ γ T pad C c) :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C₀ c₀ f N :=
  fbt_main_result_of ζ hζ β hβ γ T pad C c hT hpad hC hc
    (thc_stop_removed ζ hζ γ T pad C c hγ hT hpad hC hc hW)

end ChaosF
