module

public import ChaosF.Section7.Proofs.StgSrcA

/-! # Source clause, part B: the probe tail for families of blocked-free tuples (prefix `sts_`)

`sts_tail` (T1 of the plan): fix `k` and a probability-type measure `μ` with the family bound of `arr_probe_count`.
On the event that there are a finite set `𝒮` of injective tuples, all witnessing `Z`, each conflicting with at most
`D` members of `𝒮`, and `#𝒮 ≥ e m + k D`, the probability is at most `e^{-k}`.

Proof: the ordered families of `𝒮`-tuples are free (pairwise label-disjoint) and yield injective families witnessing
`Z`; by `sts_fam_lower` there are at least `(#𝒮 - k D)^k ≥ (e m)^k` of them, and Markov's inequality applies to their
count, whose mean is at most `m^k`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal

/-- Markov's inequality for the exponential tail: if `G ≥ (e m)^k` on `S` and `∫ G ≤ m^k`, then `μ S ≤ e^{-k}`. -/
theorem sts_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Ω → ℝ≥0∞) (hG : Measurable G)
    (S : Set Ω) (m : ℝ) (k : ℕ) (hm : 0 < m)
    (hS : ∀ Z ∈ S, ENNReal.ofReal ((Real.exp 1 * m) ^ k) ≤ G Z)
    (hint : ∫⁻ Z, G Z ∂μ ≤ ENNReal.ofReal (m ^ k)) :
    μ S ≤ ENNReal.ofReal (Real.exp (-k)) := by
  have hem : 0 ≤ Real.exp 1 * m := mul_nonneg (Real.exp_pos 1).le hm.le
  set E : ℝ≥0∞ := ENNReal.ofReal ((Real.exp 1 * m) ^ k) with hEdef
  have hEpos : E ≠ 0 := by
    rw [hEdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (mul_pos (Real.exp_pos 1) hm) k
  have hEtop : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hG.aemeasurable E
  have hEB : E * ENNReal.ofReal (Real.exp (-k)) = ENNReal.ofReal (m ^ k) := by
    rw [hEdef, ← ENNReal.ofReal_mul (pow_nonneg hem k)]
    congr 1
    have h1 : Real.exp 1 ^ k * Real.exp (-k) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      simp
    calc (Real.exp 1 * m) ^ k * Real.exp (-k) = (Real.exp 1 ^ k * Real.exp (-k)) * m ^ k := by ring
      _ = m ^ k := by rw [h1, one_mul]
  have key : E * μ S ≤ E * ENNReal.ofReal (Real.exp (-k)) := by
    calc E * μ S ≤ E * μ {Z | E ≤ G Z} := mul_le_mul_of_nonneg_left (measure_mono fun Z hZ => hS Z hZ) zero_le
      _ ≤ ∫⁻ Z, G Z ∂μ := hmk
      _ ≤ ENNReal.ofReal (m ^ k) := hint
      _ = E * ENNReal.ofReal (Real.exp (-k)) := hEB.symm
  calc μ S = E⁻¹ * (E * μ S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hEpos hEtop, one_mul]
    _ ≤ E⁻¹ * (E * ENNReal.ofReal (Real.exp (-k))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-k)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hEpos hEtop, one_mul]

/-- **T1, the probe tail on one array.** Setting of `arr_probe_count`: `μ`, the events `W τ` of the tuples,
`p` the single-tuple probability (`hfixed`), and `(N^(n+2)) p ≤ m`. Then the event that some `𝒮` of injective tuples
witnessing `Z` has bounded conflict degree `D` and `#𝒮 ≥ e m + k D` has probability at most `e^{-k}`. -/
theorem sts_tail {Ω : Type*} [MeasurableSpace Ω] {N n k : ℕ} (μ : Measure Ω)
    (W : (Fin (n + 2) → Fin N) → Set Ω) (p : ℝ≥0∞) (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (hmean : (N : ℝ≥0∞) ^ (n + 2) * p ≤ ENNReal.ofReal m)
    (hfixed : ∀ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) → μ (⋂ e, W (M e)) ≤ p ^ k) :
    μ {Z | ∃ 𝒮 : Finset (Fin (n + 2) → Fin N), (∀ τ ∈ 𝒮, Function.Injective τ ∧ Z ∈ W τ) ∧
        (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℝ) ≤ D) ∧
        Real.exp 1 * m + k * D ≤ (𝒮.card : ℝ)} ≤ ENNReal.ofReal (Real.exp (-k)) := by
  classical
  let E := fun M : Fin k → Fin (n + 2) → Fin N =>
    if Function.Injective (Function.uncurry M) then toMeasurable μ (⋂ e, W (M e)) else ∅
  have hE (M) : MeasurableSet (E M) := by
    unfold E
    split_ifs
    · exact measurableSet_toMeasurable _ _
    · exact MeasurableSet.empty
  have hE_le (M) : μ (E M) ≤ p ^ k := by
    unfold E
    split_ifs with h
    · simpa only [measure_toMeasurable] using hfixed M h
    · simp
  let G := fun Z : Ω => ∑ M, (E M).indicator (fun _ : Ω => (1 : ℝ≥0∞)) Z
  have hG : Measurable G :=
    Finset.measurable_sum _ fun M _ => measurable_const.indicator (hE M)
  have hint : ∫⁻ Z, G Z ∂μ ≤ ENNReal.ofReal (m ^ k) := by
    have hsum : (∫⁻ Z, G Z ∂μ) ≤ ((N : ℝ≥0∞) ^ (n + 2) * p) ^ k := by
      unfold G
      rw [lintegral_finsetSum _ (fun M _ => measurable_const.indicator (hE M))]
      simp_rw [lintegral_indicator_const (hE _), one_mul]
      calc
        _ ≤ ∑ _M : Fin k → Fin (n + 2) → Fin N, p ^ k :=
          Finset.sum_le_sum fun M _ => hE_le M
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, mul_pow]
    refine hsum.trans ?_
    rw [ENNReal.ofReal_pow hm.le]
    exact pow_le_pow_left₀ zero_le hmean k
  refine sts_markov μ G hG _ m k hm ?_ hint
  rintro Z ⟨𝒮, hWt, hblk, hcard⟩
  -- the conflict relation on the members of `𝒮`
  obtain ⟨Cf, hCf⟩ : ∃ Cf : {τ // τ ∈ 𝒮} → {τ // τ ∈ 𝒮} → Prop,
      ∀ t s, Cf t s ↔ ∃ a b, s.1 a = t.1 b := ⟨_, fun _ _ => Iff.rfl⟩
  have hs : ∀ t s, Cf t s → Cf s t := by
    intro t s h
    obtain ⟨a, b, h'⟩ := (hCf t s).mp h
    exact (hCf s t).mpr ⟨b, a, h'.symm⟩
  have hblock : ∀ t : {τ // τ ∈ 𝒮}, ∑ s, (if Cf t s then (fun _ => (1 : ℝ≥0∞)) s else 0) ≤ ENNReal.ofReal D := by
    intro t
    have hc := hblk t.1 t.2
    have hsum : ∑ s : {τ // τ ∈ 𝒮}, (if Cf t s then (fun _ => (1 : ℝ≥0∞)) s else 0)
        = ∑ x ∈ 𝒮, (if ∃ a b, x a = t.1 b then (1 : ℝ≥0∞) else 0) := by
      rw [← Finset.sum_coe_sort 𝒮 (fun x => if ∃ a b, x a = t.1 b then (1 : ℝ≥0∞) else 0)]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : ∃ a b, s.1 a = t.1 b <;> simp [hCf, h]
    rw [hsum, Finset.sum_boole, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hc
  have hlow : ((𝒮.card : ℝ≥0∞) - (k : ℝ≥0∞) * ENNReal.ofReal D) ^ k ≤ sts_fam Cf (fun _ => 1) k := by
    have := sts_fam_lower Cf hs (ENNReal.ofReal D) k (fun _ => 1) hblock
    simpa using this
  have hkD : (k : ℝ≥0∞) * ENNReal.ofReal D = ENNReal.ofReal (k * D) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  have hem : 0 ≤ Real.exp 1 * m := mul_nonneg (Real.exp_pos 1).le hm.le
  have h1 : ENNReal.ofReal (Real.exp 1 * m) ≤ (𝒮.card : ℝ≥0∞) - (k : ℝ≥0∞) * ENNReal.ofReal D := by
    rw [hkD]
    apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_add hem (mul_nonneg (Nat.cast_nonneg k) hD), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  -- the injective families of `𝒮`-tuples witness `Z`
  let φ : (Fin k → {τ // τ ∈ 𝒮}) → (Fin k → Fin (n + 2) → Fin N) := fun f e => (f e).1
  have hφ : Function.Injective φ := fun f g h => funext fun e => Subtype.ext (congrFun h e)
  have hterm : ∀ f : Fin k → {τ // τ ∈ 𝒮},
      (if sts_free Cf f then ∏ a, (fun _ => (1 : ℝ≥0∞)) (f a) else 0) ≤ (E (φ f)).indicator (fun _ => 1) Z := by
    intro f
    by_cases hf : sts_free Cf f
    · have hinj : Function.Injective (Function.uncurry (φ f)) := by
        rintro ⟨a, r⟩ ⟨b, r'⟩ h
        have h' : (f a).1 r = (f b).1 r' := h
        by_cases hab : a = b
        · subst hab
          have hr : r = r' := (hWt (f a).1 (f a).2).1 h'
          exact Prod.ext rfl hr
        · exact (hf a b hab ((hCf (f a) (f b)).mpr ⟨r', r, h'.symm⟩)).elim
      have hmem : Z ∈ E (φ f) := by
        have hZ : ∀ e, Z ∈ W (φ f e) := fun e => (hWt (f e).1 (f e).2).2
        unfold E
        rw [if_pos hinj]
        exact subset_toMeasurable μ _ (mem_iInter.mpr fun e => hZ e)
      rw [if_pos hf, indicator_of_mem hmem]
      simp
    · rw [if_neg hf]
      exact zero_le
  have hfam : sts_fam Cf (fun _ => 1) k ≤ G Z := by
    unfold sts_fam
    calc ∑ f : Fin k → {τ // τ ∈ 𝒮}, (if sts_free Cf f then ∏ a, (fun _ => (1 : ℝ≥0∞)) (f a) else 0)
        ≤ ∑ f, (E (φ f)).indicator (fun _ => 1) Z := Finset.sum_le_sum fun f _ => hterm f
      _ = ∑ M ∈ Finset.univ.image φ, (E M).indicator (fun _ => 1) Z :=
          (Finset.sum_image (s := Finset.univ) (g := φ)
            (f := fun M => (E M).indicator (fun _ => (1 : ℝ≥0∞)) Z) (fun f _ g _ h => hφ h)).symm
      _ ≤ ∑ M, (E M).indicator (fun _ => 1) Z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = G Z := rfl
  calc ENNReal.ofReal ((Real.exp 1 * m) ^ k) = ENNReal.ofReal (Real.exp 1 * m) ^ k :=
        ENNReal.ofReal_pow hem k
    _ ≤ ((𝒮.card : ℝ≥0∞) - (k : ℝ≥0∞) * ENNReal.ofReal D) ^ k := pow_le_pow_left₀ zero_le h1 k
    _ ≤ sts_fam Cf (fun _ => 1) k := hlow
    _ ≤ G Z := hfam

end ChaosF.Proofs
