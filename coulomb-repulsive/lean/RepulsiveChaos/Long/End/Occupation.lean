module

public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.End.Tent

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set

theorem localCountM_rescale {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    localCountM a H τ i = localCountM a 1 (τ / H) i := by
  simp [localCountM, scaledR]

theorem prefixFull_le_local_add {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (C : ℝ)
    (hocc : ∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
      localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ C * logScale p.N ^ 4)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (τ : ℝ) :
    prefixFullM p a full H s τ i ≤ prefixLocalM a H s τ i +
      (if τ ∈ Icc 0 (H * s) then C * logScale p.N ^ 4 else 0) := by
  by_cases hτ : τ ∈ Icc 0 (H * s)
  · have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
    have hm : τ / H ∈ Icc 0 p.T :=
      ⟨div_nonneg hτ.1 hpos.le,
        ((div_le_iff₀ hpos).2 (by simpa [mul_comm s H] using hτ.2)).trans hs.2⟩
    simp only [prefixFullM, prefixLocalM, if_pos hτ, localCountM_rescale _ H τ]
    linarith [hocc (τ / H) hm i]
  · simp [prefixFullM, prefixLocalM, hτ]

private theorem tentLocal_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t h : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hh : 0 ≤ h) (i : Fin n) :
    Integrable (fun u => tent t h u * prefixLocalM a H s u i) :=
  tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH hs i)
    (fun u => by
      rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
      exact prefixLocalM_le a H s u i) t h h hh le_rfl

private theorem tentFull_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hH : 0 < H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 ≤ h) (i : Fin n) :
    Integrable (fun u => tent t h u * prefixFullM p a full H s u i) := by
  classical
  let I := Icc (0 : ℝ) (H * s)
  have hmaps : MapsTo (fun u : ℝ => u / H) I (Icc 0 p.T) := by
    intro u hu
    exact ⟨div_nonneg hu.1 hH.le,
      ((div_le_iff₀ hH).2 (by simpa [mul_comm s H] using hu.2)).trans hs.2⟩
  have hx (j : Fin p.N) : ContinuousOn (fun u => full.paths.x (u / H) j) I :=
    (hfull.1 j).1.comp (continuous_id.div_const H).continuousOn hmaps
  have hcont : ContinuousOn (fun u => localCountM full.paths H u (full.embed i)) I := by
    unfold localCountM
    apply contOn_finset_sum_gen
    intro j
    have hc : ContinuousOn (fun u => scaledR full.paths H u (full.embed i) j) I :=
      ((hx (full.embed i)).sub (hx j)).norm
    have hc' : ContinuousOn (fun u => 1 + scaledR full.paths H u (full.embed i) j) I :=
      continuousOn_const.add hc
    exact hc'.rpow_const
      (fun u _ => Or.inl (ne_of_gt (by linarith [scaledR_nonneg full.paths H u (full.embed i) j])))
  have hM : AEStronglyMeasurable (fun u => prefixFullM p a full H s u i) volume := by
    have heq : (fun u => prefixFullM p a full H s u i) =
        I.indicator (fun u => localCountM full.paths H u (full.embed i)) := by
      funext u
      by_cases hu : u ∈ Icc 0 (H*s) <;> simp [prefixFullM, I, Set.indicator, hu]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      (hcont.aestronglyMeasurable measurableSet_Icc)
  apply tentK_int (fun u => prefixFullM p a full H s u i) p.N hM _ t h h hh le_rfl
  intro u
  unfold prefixFullM
  split_ifs
  · have hb := localCountM_bounds full.paths H u (full.embed i)
    simpa only [abs_of_nonneg hb.1] using hb.2
  · simp

theorem negative_from_pointwise_occupation (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      N₀ ≤ p.N → StressData p a → ∀ full : FullStress p a, full.Valid p a →
      (∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
        localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ C * logScale p.N ^ 4) →
      ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
        negativeTentBudget p a full H s rho := by
  obtain ⟨N₀, hN₀⟩ := eta_occupation_small C hC
  refine ⟨N₀, ?_⟩
  intro n p a hN ha full hfull hocc H s rho hH hs _ i j e _ _ _ t _
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  have hell : 0 < ell p H := div_pos ha.valid.2.2.2.2.2.2.2.1 (sq_pos_of_pos hpos)
  have ht := (tent_height_facts p a ha H s hH hs i).2 t
  have hh : 0 ≤ tentHeight p a H s t i := (Real.sqrt_nonneg _).trans ht.1
  have hX : 0 ≤ C * logScale p.N ^ 4 := mul_nonneg hC (by positivity)
  have hm : ∀ u, prefixFullM p a full H s u i ≤ prefixLocalM a H s u i + C * logScale p.N ^ 4 := by
    intro u
    apply (prefixFull_le_local_add p a full C hocc hH hs i u).trans
    exact add_le_add le_rfl (by split_ifs <;> first | exact le_rfl | exact hX)
  calc
    _ ≤ tentEta p + C * logScale p.N ^ 4 * tentEta p :=
      tent_budget_add t _ _ _ _ hell hh _ _ hX hm
        (tentLocal_integrable p a ha H s t _ hpos hs hh i)
        (tentFull_integrable p a full hfull H s t _ hpos hs hh i) ht.2.1 ht.2.2.1
    _ = tentEta p * (1 + C * logScale p.N ^ 4) := by ring
    _ ≤ negativeLimit p := hN₀ p.N hN

/-- G5: integrated exterior occupation on every subinterval. This is the form of
`Work.Data.outside` of Part F (after scaling length by `ε` and time by `ε/U`); it is used
together with the smallness `κ √λ ≤ N^{-Δ}` (`Work.Data.outside_small`). -/
def TentOccupation {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (C κ : ℝ) : Prop :=
  ∀ i : Fin n, ∀ t₁ ∈ Set.Icc (0:ℝ) p.T, ∀ t₂ ∈ Set.Icc t₁ p.T,
    ∫ u in t₁..t₂, ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
        (1 + relR full.paths u (full.embed i) l) ^ (-3:ℝ) ≤
      C * (logScale p.N ^ 4 * (t₂ - t₁) + κ)

/-- The full count is the count inside plus the exterior sum. -/
theorem localCountM_full_eq {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) p.T)
    (i : Fin n) :
    localCountM full.paths 1 t (full.embed i) = localCountM a 1 t i +
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
        (1 + relR full.paths t (full.embed i) l) ^ (-3:ℝ) := by
  classical
  have hax := (hfull.2 t ht).2.2
  have hr : ∀ j : Fin n, scaledR a 1 t i j =
      scaledR full.paths 1 t (full.embed i) (full.embed j) := by
    intro j
    unfold scaledR relR relX
    rw [div_one, (hax i).1, (hax j).1]
  have hin : localCountM a 1 t i =
      ∑ l ∈ (Finset.univ.filter (fun j => i ≠ j)).map full.embed,
        (1 + scaledR full.paths 1 t (full.embed i) l) ^ (-3:ℝ) := by
    rw [Finset.sum_map]
    unfold localCountM
    exact Finset.sum_congr rfl (fun j _ => by rw [hr j])
  have hsplit : Finset.univ.filter (fun j => full.embed i ≠ j) =
      (Finset.univ.filter (fun j => i ≠ j)).map full.embed ∪
        Finset.univ.filter (fun l => l ∉ Set.range full.embed) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Set.mem_range]
    constructor
    · intro hl
      by_cases h : ∃ y, full.embed y = l
      · obtain ⟨y, rfl⟩ := h
        exact Or.inl ⟨y, fun e => hl (by rw [e]), rfl⟩
      · exact Or.inr h
    · rintro (⟨y, hy, rfl⟩ | h)
      · exact fun e => hy (full.embed.injective e)
      · exact fun e => h ⟨i, e⟩
  have hdisj : Disjoint ((Finset.univ.filter (fun j => i ≠ j)).map full.embed)
      (Finset.univ.filter (fun l => l ∉ Set.range full.embed)) := by
    rw [Finset.disjoint_left]
    intro l hl h
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hl
    exact (Finset.mem_filter.1 h).2 ⟨y, rfl⟩
  rw [hin, localCountM, hsplit, Finset.sum_union hdisj]
  simp only [scaledR, div_one]

theorem exteriorSum_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) (i : Fin n) :
    ContinuousOn (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
      (1 + relR full.paths u (full.embed i) l) ^ (-3:ℝ)) (Set.Icc (0:ℝ) p.T) := by
  apply contOn_finset_sum_gen
  intro l
  have hc : ContinuousOn (fun u => relR full.paths u (full.embed i) l) (Set.Icc (0:ℝ) p.T) :=
    (((hfull.1 (full.embed i)).1).sub ((hfull.1 l).1)).norm
  exact (continuousOn_const.add hc).rpow_const (fun u _ => Or.inl
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg (relX full.paths u (full.embed i) l))).ne')

/-- The pointwise occupation bound implies the integrated one, with `κ = 0`. -/
theorem tentOccupation_of_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) (C : ℝ)
    (hocc : ∀ t ∈ Set.Icc (0:ℝ) p.T, ∀ i : Fin n,
      localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ C * logScale p.N ^ 4) :
    TentOccupation p a full C 0 := by
  intro i t₁ ht₁ t₂ ht₂
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc (0:ℝ) p.T := Set.Icc_subset_Icc ht₁.1 ht₂.2
  have hint := ((exteriorSum_continuousOn p a full hfull i).mono hsub).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht₂.1
  have h := intervalIntegral.integral_mono_on ht₂.1 hint
    (intervalIntegrable_const (c := C * logScale p.N ^ 4)) (fun u hu => by
      have h1 := hocc u (hsub hu) i
      rw [localCountM_full_eq p a full hfull (hsub hu) i] at h1
      linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

/-- The exterior part of the tent integral, from the integrated occupation. -/
private theorem tent_exterior_le {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (full : FullStress p a) (hfull : full.Valid p a) (C κ : ℝ)
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hocc : TentOccupation p a full C κ)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Set.Icc 0 p.T) (i : Fin n) (t h : ℝ)
    (hh : 0 ≤ h) :
    ∫ u, tent t h u * prefixFullM p a full H s u i ≤
      (∫ u, tent t h u * prefixLocalM a H s u i) +
        h * (C * (logScale p.N ^ 4 * (2 * h) + H * κ)) := by
  classical
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  let X : ℝ → ℝ := fun u => prefixFullM p a full H s u i - prefixLocalM a H s u i
  have hmem : ∀ u ∈ Set.Icc 0 (H*s), u / H ∈ Set.Icc 0 p.T := fun u hu =>
    ⟨div_nonneg hu.1 hpos.le,
      ((div_le_iff₀ hpos).2 (by simpa [mul_comm s H] using hu.2)).trans hs.2⟩
  have hXin : ∀ u ∈ Set.Icc 0 (H*s), X u =
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
        (1 + relR full.paths (u/H) (full.embed i) l) ^ (-3:ℝ) := by
    intro u hu
    simp only [X, prefixFullM, prefixLocalM, if_pos hu, localCountM_rescale _ H u]
    rw [localCountM_full_eq p a full hfull (hmem u hu) i]
    ring
  have hXout : ∀ u, u ∉ Set.Icc 0 (H*s) → X u = 0 := by
    intro u hu
    simp only [X, prefixFullM, prefixLocalM, if_neg hu, sub_self]
  have hX0 : ∀ u, 0 ≤ X u := by
    intro u
    by_cases hu : u ∈ Set.Icc 0 (H*s)
    · rw [hXin u hu]
      exact Finset.sum_nonneg (fun l _ => Real.rpow_nonneg
        (by have : 0 ≤ relR full.paths (u/H) (full.embed i) l := norm_nonneg _; linarith) _)
    · rw [hXout u hu]
  have hXcont : ContinuousOn X (Set.Icc 0 (H*s)) := by
    refine ContinuousOn.congr ?_ hXin
    exact (exteriorSum_continuousOn p a full hfull i).comp
      (continuous_id.div_const H).continuousOn hmem
  have hXint : Integrable X := by
    have heq : X = (Set.Icc 0 (H*s)).indicator X := by
      funext u
      by_cases hu : u ∈ Set.Icc 0 (H*s)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, hXout u hu]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).2 (hXcont.integrableOn_Icc)
  have hkey : ∫ u in Set.Icc (t-h) (t+h), X u ≤
      C * (logScale p.N ^ 4 * (2 * h) + H * κ) := by
    set lo := max (t-h) 0 with hlo
    set hi := min (t+h) (H*s) with hhi
    have hres : ∫ u in Set.Icc (t-h) (t+h), X u = ∫ u in Set.Icc lo hi, X u := by
      have hI : Set.Icc lo hi = Set.Icc (t-h) (t+h) ∩ Set.Icc 0 (H*s) := by
        rw [hlo, hhi, Set.Icc_inter_Icc]
      rw [hI]
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc Set.inter_subset_left
      intro u hu
      exact hXout u (fun h' => hu.2 ⟨hu.1, h'⟩)
    rw [hres]
    have hrhs : 0 ≤ C * (logScale p.N ^ 4 * (2 * h) + H * κ) :=
      mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hpos.le hκ))
    by_cases hle : lo ≤ hi
    swap
    · rw [Set.Icc_eq_empty hle, setIntegral_empty]
      exact hrhs
    have hlo0 : 0 ≤ lo := le_max_right _ _
    have hhiS : hi ≤ H*s := min_le_right _ _
    have h1 : lo / H ∈ Set.Icc 0 p.T := hmem lo ⟨hlo0, hle.trans hhiS⟩
    have h2 : hi / H ∈ Set.Icc (lo / H) p.T :=
      ⟨by gcongr, (hmem hi ⟨hlo0.trans hle, hhiS⟩).2⟩
    have hcongr : ∫ u in lo..hi, X u = ∫ u in lo..hi,
        (fun τ => ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
          (1 + relR full.paths τ (full.embed i) l) ^ (-3:ℝ)) (u / H) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact hXin u ⟨hlo0.trans hu.1, hu.2.trans hhiS⟩
    have hcv := intervalIntegral.integral_comp_div (a := lo) (b := hi)
      (fun τ => ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range full.embed),
        (1 + relR full.paths τ (full.embed i) l) ^ (-3:ℝ)) hpos.ne'
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hcongr,
      hcv, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (hocc i _ h1 _ h2) hpos.le).trans ?_
    have hlen : hi - lo ≤ 2 * h := by
      have h3 : hi ≤ t + h := min_le_left _ _
      have h4 : t - h ≤ lo := le_max_left _ _
      linarith
    have e : H * (C * (logScale p.N ^ 4 * (hi / H - lo / H) + κ)) =
        C * (logScale p.N ^ 4 * (hi - lo) + H * κ) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hlen (by positivity)) le_rfl) hC
  have hi1 := tentLocal_integrable p a ha H s t h hpos hs hh i
  have hi2 := tentFull_integrable p a full hfull H s t h hpos hs hh i
  have hdiff : (∫ u, tent t h u * prefixFullM p a full H s u i) -
      (∫ u, tent t h u * prefixLocalM a H s u i) =
      ∫ u, tent t h u * X u := by
    rw [← integral_sub hi2 hi1]
    congr 1
    funext u
    simp only [X]
    ring
  have hbound : ∫ u, tent t h u * X u ≤ ∫ u, h * (Set.Icc (t-h) (t+h)).indicator X u := by
    have hil : Integrable (fun u => tent t h u * X u) := by
      refine (hi2.sub hi1).congr (Filter.Eventually.of_forall (fun u => ?_))
      simp only [Pi.sub_apply, X]
      ring
    refine integral_mono hil ((hXint.indicator measurableSet_Icc).const_mul h) (fun u => ?_)
    by_cases hu : u ∈ Set.Icc (t-h) (t+h)
    · simp only [Set.indicator_of_mem hu]
      exact mul_le_mul_of_nonneg_right
        (max_le hh (by linarith [abs_nonneg (u - t)])) (hX0 u)
    · have hz : tent t h u = 0 := by
        refine max_eq_left ?_
        have : h < |u - t| := by
          by_contra hc
          have := abs_le.1 (not_lt.1 hc)
          exact hu ⟨by linarith [this.1], by linarith [this.2]⟩
        linarith
      simp only [Set.indicator_of_notMem hu, hz, zero_mul, mul_zero, le_refl]
  rw [integral_const_mul, integral_indicator measurableSet_Icc] at hbound
  have := hbound.trans (mul_le_mul_of_nonneg_left hkey hh)
  linarith

/-- G5 for one tent: the full configuration obeys the budget `η (1 + 3 C L^4)` on every tent with
`ℓ h² ≤ η` whose inner mass is at most `η`. -/
theorem tent_full_budget (C κ Δ : ℝ) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hΔ : 0 ≤ Δ) {n : ℕ}
    (p : StressParams) (a : StressPaths n) (ha : StressData p a) (full : FullStress p a)
    (hfull : full.Valid p a) (hocc : TentOccupation p a full C κ)
    (hsmall : κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ)) {H s : ℝ} (hH : speedScale p H)
    (hs : s ∈ Set.Icc 0 p.T) (i : Fin n) (t h : ℝ) (hh : 0 ≤ h)
    (hsq : ell p H * h ^ 2 ≤ tentEta p)
    (hloc : ell p H * (∫ u, tent t h u * prefixLocalM a H s u i) ≤ tentEta p) :
    ell p H * (∫ u, tent t h u * prefixFullM p a full H s u i) ≤
      tentEta p * (1 + 3 * C * logScale p.N ^ 4) := by
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 < ell p H := div_pos hlam (sq_pos_of_pos hpos)
  have hext := tent_exterior_le p a ha full hfull C κ hC hκ hocc hH hs i t h hh
  have h2N : (2:ℝ) ≤ p.N := by exact_mod_cast ha.valid.1
  have hL : 1 ≤ logScale p.N :=
    (Real.le_log_iff_exp_le (by linarith : 0 < 2 * (p.N : ℝ))).2 (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < logScale p.N := zero_lt_one.trans_le hL
  have hη : tentEta p = (logScale p.N ^ 4)⁻¹ ^ 2 := by
    unfold tentEta
    rw [Real.rpow_neg hL0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow, ← pow_mul]
  have hroot : h * Real.sqrt p.lam / H ≤ (logScale p.N ^ 4)⁻¹ := by
    have h1 : (h * Real.sqrt p.lam / H) ^ 2 = ell p H * h ^ 2 := by
      unfold ell
      rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
      ring
    have h2 : (h * Real.sqrt p.lam / H) ^ 2 ≤ ((logScale p.N ^ 4)⁻¹) ^ 2 := by
      rw [h1, ← hη]; exact hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  have hN1 : (1:ℝ) ≤ p.N := by linarith
  have hsm1 : κ * Real.sqrt p.lam ≤ 1 :=
    hsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hcross : ell p H * (h * (H * κ)) ≤ (logScale p.N ^ 4)⁻¹ := by
    have e : ell p H * (h * (H * κ)) =
        (h * Real.sqrt p.lam / H) * (κ * Real.sqrt p.lam) := by
      unfold ell
      have hs2 : Real.sqrt p.lam * Real.sqrt p.lam = p.lam := Real.mul_self_sqrt hlam.le
      calc p.lam / H ^ 2 * (h * (H * κ))
          = h * κ * (Real.sqrt p.lam * Real.sqrt p.lam) / H := by
            rw [hs2]; field_simp
        _ = _ := by ring
    rw [e]
    calc _ ≤ (logScale p.N ^ 4)⁻¹ * 1 :=
          mul_le_mul hroot hsm1 (mul_nonneg hκ (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := mul_one _
  have hη4 : (logScale p.N ^ 4)⁻¹ = tentEta p * logScale p.N ^ 4 := by
    rw [hη]
    have : logScale p.N ^ 4 ≠ 0 := (pow_pos hL0 4).ne'
    field_simp
  have hη0 : 0 ≤ tentEta p := by rw [hη]; positivity
  calc
    _ ≤ ell p H * ((∫ u, tent t h u * prefixLocalM a H s u i) +
          h * (C * (logScale p.N ^ 4 * (2 * h) + H * κ))) :=
      mul_le_mul_of_nonneg_left hext hell.le
    _ = ell p H * (∫ u, tent t h u * prefixLocalM a H s u i) +
          (2 * C * logScale p.N ^ 4 * (ell p H * h ^ 2) +
            C * (ell p H * (h * (H * κ)))) := by ring
    _ ≤ tentEta p + (2 * C * logScale p.N ^ 4 * tentEta p +
          C * (tentEta p * logScale p.N ^ 4)) := by
      refine add_le_add hloc (add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
        (mul_le_mul_of_nonneg_left (hcross.trans_eq hη4) hC))
    _ = tentEta p * (1 + 3 * C * logScale p.N ^ 4) := by ring

/-- G5: the integrated occupation and `κ √λ ≤ N^{-Δ}` imply the negative tent budget. -/
theorem negative_from_tent_occupation (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      N₀ ≤ p.N → StressData p a → ∀ full : FullStress p a, full.Valid p a →
      ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → TentOccupation p a full C κ →
      κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
      ∀ H s rho, speedScale p H → s ∈ Set.Icc 0 p.T → rho ∈ Set.Icc (1/2:ℝ) 1 →
        negativeTentBudget p a full H s rho := by
  obtain ⟨N₀, hN₀⟩ := eta_occupation_small (3 * C) (by positivity)
  refine ⟨N₀, ?_⟩
  intro n p a hN ha full hfull κ Δ hκ hΔ hocc hsmall H s rho hH hs _ i j e _ _ _ t _
  have ht := (tent_height_facts p a ha H s hH hs i).2 t
  have hh : 0 ≤ tentHeight p a H s t i := (Real.sqrt_nonneg _).trans ht.1
  exact (tent_full_budget C κ Δ hC hκ hΔ p a ha full hfull hocc hsmall hH hs i t _ hh
    ht.2.1 ht.2.2.1).trans (hN₀ p.N hN)

end RepulsiveChaos.LongEnd
