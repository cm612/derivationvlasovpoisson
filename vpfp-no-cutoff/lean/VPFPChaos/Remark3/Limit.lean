module

public import VPFPChaos.Remark3.RateBound

/-!
# Remark 3: the `R → ∞` limit and the bounded field

Proofs of `limit_R` (R3.19, `h = u` and the tenth moment from the bounds on `m_R`), `field_bounded_of`
(R3.21, bounded field under `h ≤ Λ` and a tenth-moment bound) and related results in the Remark 3 limit section.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3

/-- **R3.21 (`field_bounded_of`).** Where `h_t ≤ Λ` and `∫|v|^{10} h_t ≤ B`, the field `E[h]` is bounded at every `x`:
`field_sup_bound` for `q = h_t`. -/
theorem field_bounded_of (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ B : ℝ), 0 < Λ → 0 ≤ B → ∀ (T : ℝ≥0) (fIn : Phase → ℝ)
    (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h → ∀ t ∈ Ioo (0 : ℝ) T, (∀ z, h t z ≤ Λ) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal B →
      ∀ x : Pos, ‖fieldOf I h t x‖ ≤ C * (1 + Λ ^ (10 / 13 : ℝ) * B ^ (3 / 13 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := field_sup_bound I
  refine ⟨C, hC0, fun Λ B hΛ hB0 T fIn h hS t ht hle hmom x => ?_⟩
  have hm : Measurable (h t) := (slice_contDiff hS ht).continuous.measurable
  have hnn : ∀ z, 0 ≤ h t z := hS.nonneg t ht
  have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) ≤ 1 := (hS.mass t ht).le
  exact (hC Λ hΛ (h t) hm hnn hle hmass B hB0 hmom x).2
/-- A measurable set invariant under the periods of the position space and with null trace on the domain is null. -/
lemma null_of_periodic (G : Geometry) {S : Set Phase}
    (hinv : ∀ z : Phase, ∀ y ∈ G.periods, (z.1 + y, z.2) ∈ S ↔ z ∈ S)
    (h0 : volume (S ∩ G.domain) = 0) : volume S = 0 := by
  cases G with
  | whole => simpa [Geometry.domain, Geometry.cell] using h0
  | torus =>
    set w : (Fin 3 → ℤ) → Pos := fun p => WithLp.toLp 2 (fun i => ((p i : ℤ) : ℝ)) with hw
    have hwl : ∀ p, w p ∈ Geometry.periods .torus := fun p i => ⟨p i, by simp [hw]⟩
    have hcov : S ⊆ ⋃ p : Fin 3 → ℤ, (fun z : Phase => z + (-(w p), (0 : Pos))) ⁻¹' (S ∩ Geometry.domain .torus) := by
      intro z hz
      rw [mem_iUnion]
      set p : Fin 3 → ℤ := fun i => ⌊z.1 i⌋ with hp
      refine ⟨p, ?_⟩
      set z' : Phase := z + (-(w p), (0 : Pos)) with hz'
      have e : (z'.1 + w p, z'.2) = z := by
        refine Prod.ext ?_ ?_
        · simp [hz']
        · simp [hz']
      have hmem : z' ∈ S := by
        have := hinv z' (w p) (hwl p)
        rw [e] at this
        exact this.1 hz
      show z' ∈ S ∩ Geometry.domain .torus
      refine ⟨hmem, ?_⟩
      refine ⟨fun i => ⟨?_, ?_⟩, trivial⟩
      · have : z'.1 i = z.1 i - (p i : ℝ) := by simp [hz', hw, sub_eq_add_neg]
        rw [this]
        exact sub_nonneg.2 (Int.floor_le _)
      · have : z'.1 i = z.1 i - (p i : ℝ) := by simp [hz', hw, sub_eq_add_neg]
        rw [this]
        have := Int.lt_floor_add_one (z.1 i)
        simp only [hp]
        linarith
    refine measure_mono_null hcov (measure_iUnion_null fun p => ?_)
    rw [measure_preimage_add_right]
    exact h0


/-- **R3.19 (`limit_R`).** If `m_R(t) ≤ B` for all `R ≥ 2`, then `h_t ≤ Λ` everywhere and `∫|v|^{10} h_t ≤ B`. -/
theorem limit_R (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ)
    (hS : IsSmoothProbSolution I T fIn h) {Λ B : ℝ} (hΛ : 0 < Λ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hB : ∀ R : ℝ, 2 ≤ R → mR I.geom Λ R h t ≤ B) :
    (∀ z, h t z ≤ Λ) ∧ ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal B := by
  have hcont : Continuous (h t) := (slice_contDiff hS ht).continuous
  have hm : Measurable (h t) := hcont.measurable
  have hh0 : ∀ z, 0 ≤ h t z := hS.nonneg t ht
  have hB0 : 0 ≤ B := le_trans (mR_bounds hS hΛ (le_refl (2 : ℝ)) ht).1 (hB 2 (le_refl 2))
  -- `(h - Λ)_+ ≤ h - q_R`, so `R^{10} ∫ (h - Λ)_+ ≤ B` for all `R ≥ 2`
  have hX : ∀ R : ℝ, 2 ≤ R → ENNReal.ofReal (R ^ 10) *
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - Λ) ≤ ENNReal.ofReal B := by
    intro R hR
    refine le_trans ?_ ((mR_bounds hS hΛ hR ht).2.2.2.2.trans (ENNReal.ofReal_le_ofReal (hB R hR)))
    have hpt : ∀ z, ENNReal.ofReal (h t z - Λ) ≤ ENNReal.ofReal (h t z - qTr Λ R h t z) := by
      intro z
      refine ENNReal.ofReal_le_ofReal ?_
      unfold qTr
      split_ifs with hv
      · linarith [min_le_right (h t z) Λ]
      · linarith
    exact mul_le_mul' le_rfl (lintegral_mono hpt)
  have hX0 : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - Λ) = 0 := by
    by_contra hne
    set X := ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - Λ) with hXdef
    have hX1 : X ≤ 1 := by
      rw [hXdef, ← hS.mass t ht]
      exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by linarith)
    have hXfin : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hX1
    have hc : 0 < X.toReal := ENNReal.toReal_pos hne hXfin
    have hXc : X = ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hXfin).symm
    set c := X.toReal with hcdef
    set R : ℝ := max 2 (B / c + 1) with hRdef
    have hR2 : 2 ≤ R := le_max_left _ _
    have hRge : B / c + 1 ≤ R := le_max_right _ _
    have hR1 : R ≤ R ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have hkey := hX R hR2
    rw [hXc, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hB0] at hkey
    have h1 : R * c ≤ R ^ 10 * c := mul_le_mul_of_nonneg_right hR1 hc.le
    have h2 : (B / c + 1) * c ≤ R * c := mul_le_mul_of_nonneg_right hRge hc.le
    have h3 : (B / c + 1) * c = B / c * c + c := by ring
    have h4 : B / c * c = B := div_mul_cancel₀ B hc.ne'
    linarith
  have hSm : MeasurableSet {z : Phase | Λ < h t z} := measurableSet_lt measurable_const hm
  have hSnull : volume ({z : Phase | Λ < h t z} ∩ I.geom.domain) = 0 := by
    have hf : AEMeasurable (fun z => ENNReal.ofReal (h t z - Λ)) (volume.restrict I.geom.domain) :=
      (ENNReal.measurable_ofReal.comp (hm.sub_const Λ)).aemeasurable
    have hae : ∀ᵐ z ∂(volume.restrict I.geom.domain), ENNReal.ofReal (h t z - Λ) = 0 :=
      (lintegral_eq_zero_iff' hf).1 hX0
    have hae' := (ae_restrict_iff' (measurableSet_domain' I.geom)).1 hae
    rw [ae_iff] at hae'
    refine measure_mono_null (fun z hz => fun hc => ?_) hae'
    have h1 : 0 < h t z - Λ := sub_pos.2 hz.1
    have h2 := hc hz.2
    rw [ENNReal.ofReal_eq_zero] at h2
    linarith
  have hvol : volume {z : Phase | Λ < h t z} = 0 := by
    refine null_of_periodic I.geom ?_ hSnull
    intro z y hy
    show Λ < h t (z.1 + y, z.2) ↔ Λ < h t z
    rw [hS.periodic t ht z y hy]
  have hempty : {z : Phase | Λ < h t z} = ∅ :=
    ((isOpen_lt continuous_const hcont).measure_eq_zero_iff volume).1 hvol
  have hle : ∀ z, h t z ≤ Λ := by
    intro z
    by_contra hc
    have hz : z ∈ {z : Phase | Λ < h t z} := not_le.1 hc
    rw [hempty] at hz
    exact hz
  refine ⟨hle, ?_⟩
  have hmeasq : ∀ n : ℕ, Measurable (fun z : Phase =>
      ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ ((n : ℝ) + 2) h t z)) := fun n =>
    ENNReal.measurable_ofReal.comp
      (((measurable_snd.norm).pow_const 10).mul (measurable_qTr_slice hm))
  have hmono : Monotone (fun (n : ℕ) (z : Phase) =>
      ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ ((n : ℝ) + 2) h t z)) := by
    refine fun m n hmn z => ?_
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold qTr
    by_cases h1 : ‖z.2‖ < (m : ℝ) + 2
    · have h2 : ‖z.2‖ < (n : ℝ) + 2 := by linarith
      simp only [h1, h2, ↓reduceIte]
      exact le_rfl
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact le_min (hh0 z) hΛ.le
      · exact le_rfl
  have hsup : ∀ z : Phase, (⨆ n : ℕ, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ ((n : ℝ) + 2) h t z))
      = ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) := by
    intro z
    apply le_antisymm
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (qTr_le_h (R := (n : ℝ) + 2) hΛ hh0 z).2 (by positivity)
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖z.2‖
      have h2 : ‖z.2‖ < (n : ℝ) + 2 := by linarith
      refine le_iSup_of_le n (le_of_eq ?_)
      unfold qTr
      simp only [h2, ↓reduceIte, min_eq_left (hle z)]
  have hint : ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z)
      = ⨆ n : ℕ, ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ ((n : ℝ) + 2) h t z) := by
    have := lintegral_iSup (μ := volume.restrict I.geom.domain) hmeasq hmono
    simp only [hsup] at this
    exact this
  rw [hint]
  refine iSup_le fun n => ?_
  have hR : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact (mR_bounds hS hΛ hR ht).2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hB _ hR))

end VPFPChaos.Remark3
