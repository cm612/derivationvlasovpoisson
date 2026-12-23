module

public import VPFPChaos.Limit.Duhamel

/-!
# Group D, part 2: the linear equation (blueprint `LIMIT.md`, D3)

Existence and uniqueness for the linear Duhamel equation `h = duhamel σ fIn E h` with a bounded
Borel field `E`. Picard iterates in an exponentially weighted norm give a Cauchy sequence; the
limit is a `BSolution` by Fatou's lemma (`normB_le_liminf`) and the a.e. convergence coming from
summability of the increments. Uniqueness is the weighted singular Gronwall inequality.

Main declarations: `normB_add_le'`, `normB_le_liminf`, `limit_of_geometric`, `linear_exists_unique`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Triangle inequality for sums of fields in `B`. -/
theorem normB_add_le' (G : Geometry) (f g : Phase → ℝ) :
    normB G (fun z => f z + g z) ≤ normB G f + normB G g := by
  have h := normB_sub_le G f (fun z => -g z)
  rw [normB_neg_eq] at h
  simpa [sub_neg_eq_add] using h

/-- **Fatou for `normB`.** If `f n → g` a.e. on the domain and `‖f n‖_B ≤ c` eventually, then
`‖g‖_B ≤ c + c` (each of the two parts of `normB` is bounded separately, which avoids the
superadditivity of `liminf` in `ℝ≥0∞`). -/
theorem normB_le_liminf (G : Geometry) {f : ℕ → Phase → ℝ} (hf : ∀ n, Measurable (f n))
    {g : Phase → ℝ} (hg : Measurable g)
    (hlim : ∀ᵐ z ∂(volume.restrict G.domain), Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    {c : ℝ≥0∞} (hbd : ∀ᶠ n in atTop, normB G (f n) ≤ c) :
    normB G g ≤ c + c := by
  have hjb : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hb1 : ∀ᶠ n in atTop, eLpNorm (f n) 1 (volume.restrict G.domain) ≤ c :=
    hbd.mono fun n hn => le_trans le_self_add hn
  have hb2 : ∀ᶠ n in atTop,
      eLpNorm (fun z => jb z.2 ^ 4 • f n z) 256 (volume.restrict G.domain) ≤ c :=
    hbd.mono fun n hn => le_trans le_add_self hn
  have h1 : eLpNorm g 1 (volume.restrict G.domain) ≤ c :=
    (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hf n).aestronglyMeasurable) g
      hg.aestronglyMeasurable hlim).trans ((liminf_le_liminf hb1).trans_eq (liminf_const c))
  have h2 : eLpNorm (fun z => jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain) ≤ c :=
    (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hjb.smul (hf n)).aestronglyMeasurable) _ (hjb.smul hg).aestronglyMeasurable
      (by filter_upwards [hlim] with z hz; exact hz.const_smul (jb z.2 ^ 4))).trans
      ((liminf_le_liminf hb2).trans_eq (liminf_const c))
  exact add_le_add h1 h2

/-- Geometric tail bound: increments with `‖X_{j+1} - X_j‖_B ≤ K (1/2)^j` give
`‖X_{j+k} - X_j‖_B ≤ 2 K (1/2)^j (1 - (1/2)^k)`. -/
theorem geom_tail (G : Geometry) (X : ℕ → Phase → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ j : ℕ, normB G (fun z => X (j + 1) z - X j z) ≤ ENNReal.ofReal (K * (1 / 2) ^ j))
    (j k : ℕ) :
    normB G (fun z => X (j + k) z - X j z)
      ≤ ENNReal.ofReal (2 * K * (1 / 2) ^ j * (1 - (1 / 2) ^ k)) := by
  induction k with
  | zero =>
    have e : (fun z => X (j + 0) z - X j z) = fun _ => (0 : ℝ) := by
      funext z
      simp
    rw [e]
    simp [normB]
  | succ k ih =>
    show normB G (fun z => X (j + k + 1) z - X j z)
      ≤ ENNReal.ofReal (2 * K * (1 / 2) ^ j * (1 - (1 / 2) ^ (k + 1)))
    have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have hpos1 : 0 ≤ K * (1 / 2 : ℝ) ^ (j + k) := mul_nonneg hK (by positivity)
    have hpos2 : 0 ≤ 2 * K * (1 / 2 : ℝ) ^ j * (1 - (1 / 2) ^ k) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hK) (by positivity)) hnn
    calc normB G (fun z => X (j + k + 1) z - X j z)
        = normB G (fun z => (X (j + k + 1) z - X (j + k) z) + (X (j + k) z - X j z)) := by
          congr 1
          funext z
          ring
      _ ≤ normB G (fun z => X (j + k + 1) z - X (j + k) z)
          + normB G (fun z => X (j + k) z - X j z) := normB_add_le' G _ _
      _ ≤ ENNReal.ofReal (K * (1 / 2) ^ (j + k))
          + ENNReal.ofReal (2 * K * (1 / 2) ^ j * (1 - (1 / 2) ^ k)) :=
          add_le_add (hd (j + k)) ih
      _ = ENNReal.ofReal (K * (1 / 2) ^ (j + k) + 2 * K * (1 / 2) ^ j * (1 - (1 / 2) ^ k)) :=
          (ENNReal.ofReal_add hpos1 hpos2).symm
      _ ≤ ENNReal.ofReal (2 * K * (1 / 2) ^ j * (1 - (1 / 2) ^ (k + 1))) :=
          ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_add, pow_succ]; ring))

/-- A sequence with summable `B`-increments converges a.e. on the domain. -/
theorem geom_ae_limit (G : Geometry) {X : ℕ → Phase → ℝ} (hXm : ∀ n, Measurable (X n))
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ j : ℕ, normB G (fun z => X (j + 1) z - X j z) ≤ ENNReal.ofReal (K * (1 / 2) ^ j)) :
    ∀ᵐ z ∂(volume.restrict G.domain), ∃ L : ℝ, Tendsto (fun n => X n z) atTop (𝓝 L) := by
  have hdm : ∀ j : ℕ, Measurable (fun z => X (j + 1) z - X j z) :=
    fun j => (hXm (j + 1)).sub (hXm j)
  have hfin : ∫⁻ z in G.domain, ∑' j, ‖X (j + 1) z - X j z‖ₑ < ⊤ := by
    rw [lintegral_tsum (fun j => (hdm j).eNorm.aemeasurable)]
    calc ∑' j, ∫⁻ z in G.domain, ‖X (j + 1) z - X j z‖ₑ
        ≤ ∑' j, ENNReal.ofReal (K * (1 / 2) ^ j) :=
          tsum_le_tsum fun j => (lintegral_enorm_le_normB G (hdm j)).trans (hd j)
      _ = ENNReal.ofReal (∑' j, K * (1 / 2) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hK (by positivity))
            (summable_geometric_two.mul_left K)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae : ∀ᵐ z ∂(volume.restrict G.domain), ∑' j, ‖X (j + 1) z - X j z‖ₑ < ⊤ :=
    ae_lt_top (Measurable.tsum fun j => (hdm j).eNorm) hfin.ne
  filter_upwards [hae] with z hz
  have hsum : Summable (fun j => ‖X (j + 1) z - X j z‖) := by
    have := ENNReal.summable_toReal hz.ne
    convert this using 2 with j
    simp
  have hsd : Summable (fun j => X (j + 1) z - X j z) := hsum.of_norm
  refine ⟨X 0 z + ∑' j, (X (j + 1) z - X j z), ?_⟩
  have hteq : (fun n => X n z) = fun n => X 0 z + ∑ i ∈ Finset.range n, (X (i + 1) z - X i z) := by
    funext n
    have := Finset.sum_range_sub (fun n => X n z) n
    linarith
  rw [hteq]
  exact tendsto_const_nhds.add hsd.hasSum.tendsto_sum_nat

/-- **Abstract limit lemma.** Given jointly measurable periodic `H n` with geometrically summable
`B`-increments on `[0,T]` and `‖H 0‖_B ≤ K0`, the pointwise limsup `h` is a `BSolution` with
`‖h_t - H_j(t)‖_B ≤ 4K (1/2)^j` for `t ∈ [0,T]`. -/
theorem geom_limit (G : Geometry) (T : ℝ) {H : ℕ → ℝ → Phase → ℝ}
    (hHm : ∀ n, Measurable (fun p : ℝ × Phase => H n p.1 p.2))
    (hHper : ∀ n t, ∀ y ∈ G.periods, ∀ z : Phase, H n t (z.1 + y, z.2) = H n t z)
    {K K0 : ℝ} (hK : 0 ≤ K) (hK0 : 0 ≤ K0)
    (h0 : ∀ t ∈ Icc (0 : ℝ) T, normB G (H 0 t) ≤ ENNReal.ofReal K0)
    (hdiff : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      normB G (fun z => H (j + 1) t z - H j t z) ≤ ENNReal.ofReal (K * (1 / 2) ^ j)) :
    ∃ h : ℝ → Phase → ℝ, BSolution G T h (K0 + 4 * K) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
        normB G (fun z => h t z - H j t z) ≤ ENNReal.ofReal (4 * K * (1 / 2) ^ j) := by
  have hmeas : Measurable (fun p : ℝ × Phase => limsup (fun n => H n p.1 p.2) atTop) :=
    Measurable.limsup hHm
  have hslice : ∀ t : ℝ, Measurable (fun z : Phase => limsup (fun n => H n t z) atTop) :=
    fun t => measurable_slice_of hmeas t
  have hconv : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain),
      Tendsto (fun n => H n t z) atTop (𝓝 (limsup (fun n => H n t z) atTop)) := by
    intro t ht
    filter_upwards [geom_ae_limit G (fun n => measurable_slice_of (hHm n) t) hK
      (fun j => hdiff j t ht)] with z hz
    obtain ⟨L, hL⟩ := hz
    rw [hL.limsup_eq]
    exact hL
  have hfat : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      normB G (fun z => limsup (fun n => H n t z) atTop - H j t z)
        ≤ ENNReal.ofReal (4 * K * (1 / 2) ^ j) := by
    intro j t ht
    have hc : 0 ≤ 2 * K * (1 / 2 : ℝ) ^ j := mul_nonneg (mul_nonneg two_pos.le hK) (by positivity)
    have hb : ∀ᶠ n in atTop, normB G (fun z => H n t z - H j t z)
        ≤ ENNReal.ofReal (2 * K * (1 / 2) ^ j) := by
      refine (eventually_ge_atTop j).mono fun n hn => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine (geom_tail G (fun n z => H n t z) hK (fun j => hdiff j t ht) j k).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right hc (sub_le_self 1 (by positivity))
    have hF := normB_le_liminf G
      (f := fun n z => H n t z - H j t z)
      (fun n => (measurable_slice_of (hHm n) t).sub (measurable_slice_of (hHm j) t))
      (g := fun z => limsup (fun n => H n t z) atTop - H j t z)
      ((hslice t).sub (measurable_slice_of (hHm j) t))
      (by filter_upwards [hconv t ht] with z hz; exact hz.sub_const (H j t z)) hb
    refine hF.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hc hc]
    congr 1
    ring
  refine ⟨fun t z => limsup (fun n => H n t z) atTop, ⟨hmeas, ?_, ?_⟩, fun j t ht => hfat j t ht⟩
  · intro t y hy z
    show limsup (fun n => H n t (z.1 + y, z.2)) atTop = limsup (fun n => H n t z) atTop
    congr 1
    funext n
    exact hHper n t y hy z
  · intro t ht
    have e : (fun z => limsup (fun n => H n t z) atTop)
        = fun z => (limsup (fun n => H n t z) atTop - H 0 t z) + H 0 t z := by
      funext z
      ring
    have hsplit : normB G (fun z => limsup (fun n => H n t z) atTop)
        ≤ normB G (fun z => limsup (fun n => H n t z) atTop - H 0 t z) + normB G (H 0 t) := by
      rw [e]
      exact normB_add_le' G _ _
    refine hsplit.trans ?_
    calc normB G (fun z => limsup (fun n => H n t z) atTop - H 0 t z) + normB G (H 0 t)
        ≤ ENNReal.ofReal (4 * K * (1 / 2) ^ 0) + ENNReal.ofReal K0 :=
          add_le_add (hfat 0 t ht) (h0 t ht)
      _ = ENNReal.ofReal (K0 + 4 * K) := by
          rw [pow_zero, mul_one, ← ENNReal.ofReal_add (by linarith) hK0]
          congr 1
          ring

/-! ## Real-analysis constants for the weighted Picard estimate -/

/-- Choice of the exponential rate: `a Γ(1/2) (1/λ)^{1/2} ≤ 1/2` for some `λ > 0`. -/
theorem choose_rate (a Gm : ℝ) (ha : 0 ≤ a) (hGm : 0 ≤ Gm) :
    ∃ lam : ℝ, 0 < lam ∧ a * ((1 / lam) ^ (1 / 2 : ℝ) * Gm) ≤ 1 / 2 := by
  have hpos : 0 < 2 * (a * Gm + 1) := by positivity
  set ε : ℝ := 1 / (2 * (a * Gm + 1)) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨1 / ε ^ 2, by positivity, ?_⟩
  have h1 : (1 / (1 / ε ^ 2) : ℝ) = ε ^ 2 := by field_simp
  have h2 : ((1 / (1 / ε ^ 2) : ℝ)) ^ (1 / 2 : ℝ) = ε := by
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq hεpos.le]
  rw [h2]
  have hεmul : ε * (2 * (a * Gm + 1)) = 1 := by
    rw [hε]
    field_simp
  have hX : 0 ≤ a * Gm * ε := by positivity
  nlinarith [mul_nonneg hX hpos.le]

/-- The Gamma-type bound for the reflected kernel: `∫_0^t (t-s)^{-1/2} e^{-λ(t-s)} ds ≤ (1/λ)^{1/2} Γ(1/2)`. -/
theorem kernel_rate_integral {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s))))
      ≤ ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
  have hnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)) :=
    fun r hr => mul_nonneg (Real.rpow_nonneg hr _) (Real.exp_pos _).le
  have hmeasF : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  -- reflection `s ↦ t - s` turns the integral over `(0,t]` into one over `[0,t)`
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
  have hR : ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s))))
      = ∫⁻ r, (Ico (0 : ℝ) t).indicator
          (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) r := by
    rw [← lintegral_indicator measurableSet_Ioc]
    have hind : Measurable ((Ioc (0 : ℝ) t).indicator
        (fun s : ℝ => ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))))) :=
      Measurable.indicator (ENNReal.measurable_ofReal.comp (by fun_prop)) measurableSet_Ioc
    calc ∫⁻ s, (Ioc (0 : ℝ) t).indicator
            (fun s : ℝ => ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s))))) s
        = ∫⁻ r, (Ioc (0 : ℝ) t).indicator
            (fun s : ℝ => ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s))))) (t - r) :=
          (hmp.lintegral_comp hind).symm
      _ = ∫⁻ r, (Ico (0 : ℝ) t).indicator
          (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) r := by
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ico (0 : ℝ) t
          · have h1 : t - r ∈ Ioc (0 : ℝ) t := by
              simp only [Set.mem_Ico, Set.mem_Ioc] at hr ⊢
              constructor <;> linarith [hr.1, hr.2]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem hr, sub_sub_cancel]
          · have h1 : t - r ∉ Ioc (0 : ℝ) t := by
              rintro ⟨h2, h3⟩
              exact hr ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hr]
  -- enlarge `[0,t)` to `[0,∞)` and then to `(0,∞)`
  have hle : ∫⁻ r, (Ico (0 : ℝ) t).indicator
      (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) r
      ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))) := by
    calc ∫⁻ r, (Ico (0 : ℝ) t).indicator
          (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) r
        ≤ ∫⁻ r, (Ici (0 : ℝ)).indicator
          (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))) r :=
          lintegral_mono fun r => Set.indicator_le_indicator_of_subset Ico_subset_Ici_self
            (fun _ => zero_le) r
      _ = ∫⁻ r in Ici (0 : ℝ), ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))) :=
          lintegral_indicator measurableSet_Ici _
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))) :=
          setLIntegral_congr Ioi_ae_eq_Ici.symm
  -- the Gamma integral
  have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := lam)
      (by norm_num) one_pos hlam
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  have hval : ∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))
      = (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    have e : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := lam) (by norm_num) hlam
    rw [e] at this
    exact this
  have hconv : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r)))
      = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hnn r (le_of_lt hr)
  rw [hR]
  refine hle.trans ?_
  rw [hconv, hval]

/-! ## Clipped field and Picard iterates -/

/-- The field `E` restricted to the time interval `[0,T]` (zero outside), so that the bound on `E`
holds for all times. It agrees with `E` for `t ∈ [0,T]`. -/
noncomputable def clipE (T : ℝ) (E : ℝ → Pos → Pos) : ℝ → Pos → Pos :=
  fun t x => if t ∈ Icc (0 : ℝ) T then E t x else 0

theorem clipE_measurable (T : ℝ) {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) :
    Measurable fun p : ℝ × Pos => clipE T E p.1 p.2 := by
  unfold clipE
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hE measurable_const

theorem clipE_periodic (G : Geometry) (T : ℝ) {E : ℝ → Pos → Pos}
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) :
    ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, clipE T E t (x + y) = clipE T E t x := by
  intro t y hy x
  unfold clipE
  split_ifs
  · exact hEper t y hy x
  · rfl

theorem clipE_bound (T : ℝ) {E : ℝ → Pos → Pos} {M : ℝ} (hM0 : 0 ≤ M)
    (hEM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) : ∀ t x, ‖clipE T E t x‖ ≤ M := by
  intro t x
  unfold clipE
  split_ifs with h
  · exact hEM t h x
  · simpa using hM0

/-- The Duhamel map only sees the field on `[0,t]`, so clipping does not change it for `t ∈ [0,T]`. -/
theorem duhamel_clip (σ : ℝ) (fIn : Phase → ℝ) (T : ℝ) {E : ℝ → Pos → Pos}
    (h : ℝ → Phase → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Phase) :
    duhamel σ fIn (clipE T E) h t z = duhamel σ fIn E h t z := by
  unfold duhamel
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [clipE, if_pos hsT]

/-- Picard iterates of the linear equation: `P_0 = S_t f_in`, `P_{j+1} = duhamel(P_j)`. -/
noncomputable def linearPicard (σ : ℝ) (fIn : Phase → ℝ) (Ec : ℝ → Pos → Pos) :
    ℕ → ℝ → Phase → ℝ
  | 0 => fun t z => Sfree σ t fIn z
  | j + 1 => fun t z => duhamel σ fIn Ec (linearPicard σ fIn Ec j) t z

theorem linearPicard_measurable (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn) {Ec : ℝ → Pos → Pos}
    (hEc : Measurable fun p : ℝ × Pos => Ec p.1 p.2) (j : ℕ) :
    Measurable fun p : ℝ × Phase => linearPicard σ fIn Ec j p.1 p.2 := by
  induction j with
  | zero => exact measurable_Sfree σ hf
  | succ j ih => exact duhamel_measurable σ hf hEc (h := linearPicard σ fIn Ec j) ih

theorem linearPicard_periodic (G : Geometry) (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    {Ec : ℝ → Pos → Pos} (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, Ec t (x + y) = Ec t x) (j : ℕ) :
    ∀ t, ∀ y ∈ G.periods, ∀ z : Phase,
      linearPicard σ fIn Ec j t (z.1 + y, z.2) = linearPicard σ fIn Ec j t z := by
  induction j with
  | zero =>
    intro t y hy z
    exact Sfree_periodic G σ t hper y hy z
  | succ j ih =>
    intro t y hy z
    exact duhamel_periodic G σ hper hEper (h := linearPicard σ fIn Ec j) ih t y hy z

/-! ## Weighted estimates for the Picard iterates -/

/-- Moving the exponential weight `e^{-λt}` into the kernel: `e^{-λt} ∫ k(t-s) Y_s ds ≤ B ∫ k(t-s) e^{-λ(t-s)} ds`
whenever `e^{-λs} Y_s ≤ B` on `(0,t]`. -/
theorem weight_shift {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B) {A : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    {Y : ℝ → ℝ≥0∞}
    (hY : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-(lam * s))) * Y s ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (Real.exp (-(lam * t)))
        * (A * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s)
      ≤ A * ENNReal.ofReal B
        * ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) := by
  have hne : ENNReal.ofReal (Real.exp (-(lam * t))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
      ENNReal.ofReal (Real.exp (-(lam * t))) * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s)
        ≤ ENNReal.ofReal B
          * ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) := by
    intro s hs
    have hs0 : 0 ≤ t - s := by linarith [hs.2]
    have hk : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs0 _
    have hsplit : Real.exp (-(lam * t)) = Real.exp (-(lam * (t - s))) * Real.exp (-(lam * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hY' := hY s hs
    rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos (-(lam * (t - s)))).le,
      ENNReal.ofReal_mul hk]
    calc ENNReal.ofReal (Real.exp (-(lam * (t - s)))) * ENNReal.ofReal (Real.exp (-(lam * s)))
          * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s)
        = ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (Real.exp (-(lam * (t - s))))
          * (ENNReal.ofReal (Real.exp (-(lam * s))) * Y s) := by ring
      _ ≤ ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (Real.exp (-(lam * (t - s))))
          * ENNReal.ofReal B := mul_le_mul_of_nonneg_left hY' zero_le
      _ = ENNReal.ofReal B * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (Real.exp (-(lam * (t - s))))) := by
          ring
  have hI : ∫⁻ s in Ioc (0 : ℝ) t,
      ENNReal.ofReal (Real.exp (-(lam * t))) * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s)
        = ENNReal.ofReal (Real.exp (-(lam * t)))
          * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s :=
    lintegral_const_mul' _ _ hne
  calc ENNReal.ofReal (Real.exp (-(lam * t)))
        * (A * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s)
      = A * ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-(lam * t))) * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s) := by
        rw [hI]
        ring
    _ ≤ A * ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal B * ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc (fun s hs => hpt s hs)) zero_le
    _ = A * (ENNReal.ofReal B * ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s))))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = A * ENNReal.ofReal B
        * ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) := by
        ring

/-- Partial geometric tail for finitely many increments. -/
theorem tail_partial (G : Geometry) (X : ℕ → Phase → ℝ) {Ku : ℝ} (hKu : 0 ≤ Ku) (N : ℕ)
    (hd : ∀ i : ℕ, i < N → normB G (fun z => X (i + 1) z - X i z) ≤ ENNReal.ofReal (Ku * (1 / 2) ^ i)) :
    ∀ m : ℕ, m ≤ N →
      normB G (fun z => X m z - X 0 z) ≤ ENNReal.ofReal (2 * Ku * (1 - (1 / 2) ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have e : (fun z => X 0 z - X 0 z) = fun _ => (0 : ℝ) := by
      funext z
      simp
    rw [e]
    simp [normB]
  | succ m ih =>
    intro hm
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have hmN : m < N := Nat.lt_of_succ_le hm
    have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have hpos1 : 0 ≤ Ku * (1 / 2 : ℝ) ^ m := mul_nonneg hKu (by positivity)
    have hpos2 : 0 ≤ 2 * Ku * (1 - (1 / 2 : ℝ) ^ m) := mul_nonneg (mul_nonneg two_pos.le hKu) hnn
    calc normB G (fun z => X (m + 1) z - X 0 z)
        = normB G (fun z => (X (m + 1) z - X m z) + (X m z - X 0 z)) := by
          congr 1
          funext z
          ring
      _ ≤ normB G (fun z => X (m + 1) z - X m z) + normB G (fun z => X m z - X 0 z) :=
          normB_add_le' G _ _
      _ ≤ ENNReal.ofReal (Ku * (1 / 2) ^ m) + ENNReal.ofReal (2 * Ku * (1 - (1 / 2) ^ m)) :=
          add_le_add (hd m hmN) (ih hm')
      _ = ENNReal.ofReal (Ku * (1 / 2) ^ m + 2 * Ku * (1 - (1 / 2) ^ m)) :=
          (ENNReal.ofReal_add hpos1 hpos2).symm
      _ ≤ ENNReal.ofReal (2 * Ku * (1 - (1 / 2) ^ (m + 1))) :=
          ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_succ]; ring))

/-- Unweighting: `e^{-λt} X ≤ c` on `[0,T]` gives `X ≤ e^{λT} c`. -/
theorem unweight {lam T t c : ℝ} (hlam0 : 0 ≤ lam) (ht : t ∈ Icc (0 : ℝ) T) (hc : 0 ≤ c)
    {X : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp (-(lam * t))) * X ≤ ENNReal.ofReal c) :
    X ≤ ENNReal.ofReal (Real.exp (lam * T) * c) := by
  have h1 : ENNReal.ofReal (Real.exp (lam * t)) * ENNReal.ofReal (Real.exp (-(lam * t))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  calc X = ENNReal.ofReal (Real.exp (lam * t)) * (ENNReal.ofReal (Real.exp (-(lam * t))) * X) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (lam * t)) * ENNReal.ofReal c :=
        mul_le_mul_of_nonneg_left h zero_le
    _ ≤ ENNReal.ofReal (Real.exp (lam * T)) * ENNReal.ofReal c :=
        mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hlam0))) zero_le
    _ = ENNReal.ofReal (Real.exp (lam * T) * c) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- **Uniform increments of the Picard iterates.** There are constants `K0, Ku` such that
`‖P_0 t‖_B ≤ K0` and `‖P_{j+1} t - P_j t‖_B ≤ Ku (1/2)^j` for all `t ∈ [0,T]` and all `j`. -/
theorem picard_diff_bounds (G : Geometry) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1) (σ : ℝ) (hσ : 0 < σ)
    {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB G fIn < ⊤)
    {Ec : ℝ → Pos → Pos} (hEc : Measurable fun p : ℝ × Pos => Ec p.1 p.2)
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, Ec t (x + y) = Ec t x)
    {M : ℝ} (hM0 : 0 ≤ M) (hEM : ∀ t x, ‖Ec t x‖ ≤ M) :
    ∃ K0 Ku : ℝ, 0 ≤ K0 ∧ 0 ≤ Ku ∧
      (∀ t ∈ Icc (0 : ℝ) T, normB G (linearPicard σ fIn Ec 0 t) ≤ ENNReal.ofReal K0) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
        normB G (fun z => linearPicard σ fIn Ec (j + 1) t z - linearPicard σ fIn Ec j t z)
          ≤ ENNReal.ofReal (Ku * (1 / 2) ^ j) := by
  obtain ⟨C, hC0, hCsub⟩ := duhamel_sub_bound G σ hσ
  obtain ⟨C2, hC20, hCsf⟩ := duhamel_minus_Sfree_bound G σ hσ
  obtain ⟨Cs, hCs0, hCs⟩ := Sfree_normB_le G σ hσ
  have hT1 : T ≤ 1 := hT.2
  have hT0 : 0 < T := hT.1
  -- constants
  have ha : 0 ≤ max C C2 * M := mul_nonneg (le_trans hC0 (le_max_left _ _)) hM0
  have hCa : C * M ≤ max C C2 * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
  have hCa2 : C2 * M ≤ max C C2 * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
  obtain ⟨lam, hlam, hrate⟩ :=
    choose_rate (max C C2 * M) (Real.Gamma (1 / 2)) ha (Real.Gamma_pos_of_pos (by norm_num)).le
  have hlam0 : 0 ≤ lam := hlam.le
  have hGam : 0 ≤ Real.Gamma (1 / 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hG' : 0 ≤ (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hGam
  -- uniform bound on the free semigroup
  have hc1 : 0 ≤ max Cs 1 := le_trans zero_le_one (le_max_right _ _)
  have hsfree : ∀ t ∈ Icc (0 : ℝ) T,
      normB G (Sfree σ t fIn) ≤ ENNReal.ofReal (max Cs 1) * normB G fIn := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · have hS : Sfree σ t fIn = fIn := by
        rw [← h0]
        unfold Sfree
        simp
      rw [hS]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact (hCs t ⟨hpos, ht.2.trans hT1⟩ fIn hf hper).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = max Cs 1 * (normB G fIn).toReal := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by
    rw [hK0def]
    exact mul_nonneg hc1 ENNReal.toReal_nonneg
  have hK0ofReal : ENNReal.ofReal K0 = ENNReal.ofReal (max Cs 1) * normB G fIn := by
    rw [hK0def, ENNReal.ofReal_mul hc1, ENNReal.ofReal_toReal hfin.ne]
  have hP0 : ∀ t ∈ Icc (0 : ℝ) T, normB G (linearPicard σ fIn Ec 0 t) ≤ ENNReal.ofReal K0 := by
    intro t ht
    rw [hK0ofReal]
    exact hsfree t ht
  obtain ⟨Ku, hKudef⟩ : ∃ Ku : ℝ, Ku = Real.exp (lam * T) * K0 := ⟨_, rfl⟩
  have hKu : 0 ≤ Ku := by
    rw [hKudef]
    exact mul_nonneg (Real.exp_pos _).le hK0
  refine ⟨K0, Ku, hK0, hKu, hP0, ?_⟩
  -- the weighted estimate by strong induction
  have hΦ : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-(lam * t)))
        * normB G (fun z => linearPicard σ fIn Ec (j + 1) t z - linearPicard σ fIn Ec j t z)
        ≤ ENNReal.ofReal (K0 * (1 / 2) ^ j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro t ht
      rcases j with _ | k
      · -- base case: the minus-Sfree estimate
        have hmeas0 : Measurable fun p : ℝ × Phase => linearPicard σ fIn Ec 0 p.1 p.2 :=
          linearPicard_measurable σ hf hEc 0
        have hper0 : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase,
            linearPicard σ fIn Ec 0 t (z.1 + y, z.2) = linearPicard σ fIn Ec 0 t z :=
          linearPicard_periodic G σ hf hper hEper 0
        have hbd0 : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (linearPicard σ fIn Ec 0 t) ≤ K :=
          ⟨Real.toNNReal K0, fun t ht => hP0 t ht⟩
        have hb := hCsf M hM0 T hT fIn Ec hEc hEper hEM (linearPicard σ fIn Ec 0) hmeas0 hper0 hbd0 t ht
        have hY : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-(lam * s)))
            * normB G (linearPicard σ fIn Ec 0 s) ≤ ENNReal.ofReal K0 := by
          intro s hs
          calc ENNReal.ofReal (Real.exp (-(lam * s))) * normB G (linearPicard σ fIn Ec 0 s)
              ≤ 1 * normB G (linearPicard σ fIn Ec 0 s) :=
                mul_le_mul_of_nonneg_right
                  (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
                    (neg_nonpos.2 (mul_nonneg hlam0 hs.1.le)))) zero_le
            _ = normB G (linearPicard σ fIn Ec 0 s) := one_mul _
            _ ≤ ENNReal.ofReal K0 := hP0 s ⟨hs.1.le, hs.2.trans ht.2⟩
        have hws := weight_shift (A := ENNReal.ofReal (max C C2 * M)) (B := K0) hlam0 hK0 ht.1
          (Y := fun s => normB G (linearPicard σ fIn Ec 0 s)) hY
        calc ENNReal.ofReal (Real.exp (-(lam * t)))
              * normB G (fun z => linearPicard σ fIn Ec (0 + 1) t z - linearPicard σ fIn Ec 0 t z)
            ≤ ENNReal.ofReal (Real.exp (-(lam * t)))
                * (ENNReal.ofReal (max C C2 * M)
                  * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                      * normB G (linearPicard σ fIn Ec 0 s)) := by
              refine mul_le_mul_of_nonneg_left (hb.trans ?_) zero_le
              exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCa2) zero_le
          _ ≤ ENNReal.ofReal (max C C2 * M) * ENNReal.ofReal K0
                * ∫⁻ s in Ioc (0 : ℝ) t,
                  ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) := hws
          _ ≤ ENNReal.ofReal (max C C2 * M) * ENNReal.ofReal K0
                * ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) :=
              mul_le_mul_of_nonneg_left (kernel_rate_integral hlam t) zero_le
          _ = ENNReal.ofReal (max C C2 * M * K0 * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) := by
              rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hK0)]
          _ ≤ ENNReal.ofReal (K0 * (1 / 2) ^ 0) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [pow_zero, mul_one]
              have h1 : max C C2 * M * K0 * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))
                  = K0 * (max C C2 * M * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) := by ring
              rw [h1]
              nlinarith [hrate, hK0]
      · -- inductive step: use the bounds on `P_{k+1}` and `P_k` from the increments of lower index
        have hunw : ∀ i ≤ k, ∀ t ∈ Icc (0 : ℝ) T,
            normB G (fun z => linearPicard σ fIn Ec (i + 1) t z - linearPicard σ fIn Ec i t z)
              ≤ ENNReal.ofReal (Ku * (1 / 2) ^ i) := by
          intro i hi t ht
          have := ih i (by omega) t ht
          rw [hKudef]
          have e2 : Real.exp (lam * T) * K0 * (1 / 2) ^ i
              = Real.exp (lam * T) * (K0 * (1 / 2) ^ i) := by ring
          rw [e2]
          exact unweight hlam0 ht (mul_nonneg hK0 (by positivity)) this
        have hbdP : ∀ m ≤ k + 1, ∀ t ∈ Icc (0 : ℝ) T,
            normB G (linearPicard σ fIn Ec m t) ≤ ENNReal.ofReal (2 * Ku + K0) := by
          intro m hm t ht
          have hT' := tail_partial G (fun n z => linearPicard σ fIn Ec n t z) hKu (k + 1)
            (fun i hi => hunw i (by omega) t ht) m hm
          have e : (fun z => linearPicard σ fIn Ec m t z)
              = fun z => (linearPicard σ fIn Ec m t z - linearPicard σ fIn Ec 0 t z)
                  + linearPicard σ fIn Ec 0 t z := by
            funext z
            ring
          show normB G (fun z => linearPicard σ fIn Ec m t z) ≤ _
          rw [e]
          refine (normB_add_le' G (fun z => linearPicard σ fIn Ec m t z - linearPicard σ fIn Ec 0 t z)
            (linearPicard σ fIn Ec 0 t)).trans ?_
          refine (add_le_add hT' (hP0 t ht)).trans ?_
          calc ENNReal.ofReal (2 * Ku * (1 - (1 / 2) ^ m)) + ENNReal.ofReal K0
              ≤ ENNReal.ofReal (2 * Ku) + ENNReal.ofReal K0 :=
                add_le_add (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by linarith)
                  (sub_le_self 1 (by positivity)))) le_rfl
            _ = ENNReal.ofReal (2 * Ku + K0) := (ENNReal.ofReal_add (by linarith) hK0).symm
        have hbdK : ∀ m ≤ k + 1, ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
            normB G (linearPicard σ fIn Ec m t) ≤ K :=
          fun m hm => ⟨Real.toNNReal (2 * Ku + K0), fun t ht => hbdP m hm t ht⟩
        have hsub := hCsub M hM0 T hT fIn Ec hEc hEper hEM (linearPicard σ fIn Ec (k + 1))
          (linearPicard σ fIn Ec k) (linearPicard_measurable σ hf hEc (k + 1))
          (linearPicard_measurable σ hf hEc k) (linearPicard_periodic G σ hf hper hEper (k + 1))
          (linearPicard_periodic G σ hf hper hEper k) (hbdK (k + 1) le_rfl) (hbdK k (by omega)) t ht
        have hB : 0 ≤ K0 * (1 / 2) ^ k := mul_nonneg hK0 (by positivity)
        have hY : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-(lam * s)))
            * normB G (fun w => linearPicard σ fIn Ec (k + 1) s w - linearPicard σ fIn Ec k s w)
            ≤ ENNReal.ofReal (K0 * (1 / 2) ^ k) := fun s hs =>
          ih k (by omega) s ⟨hs.1.le, hs.2.trans ht.2⟩
        have hws := weight_shift (A := ENNReal.ofReal (max C C2 * M)) (B := K0 * (1 / 2) ^ k) hlam0 hB ht.1
          (Y := fun s => normB G (fun w => linearPicard σ fIn Ec (k + 1) s w - linearPicard σ fIn Ec k s w)) hY
        have hfinal : max C C2 * M * (K0 * (1 / 2) ^ k) * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))
            ≤ K0 * (1 / 2) ^ (k + 1) := by
          have h2 : max C C2 * M * (K0 * (1 / 2) ^ k) * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))
              = (K0 * (1 / 2) ^ k) * (max C C2 * M * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) := by
            ring
          rw [h2, pow_succ]
          calc (K0 * (1 / 2) ^ k) * (max C C2 * M * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)))
              ≤ (K0 * (1 / 2) ^ k) * (1 / 2) := mul_le_mul_of_nonneg_left hrate hB
            _ = K0 * ((1 / 2) ^ k * (1 / 2)) := by ring
        calc ENNReal.ofReal (Real.exp (-(lam * t)))
              * normB G (fun z => linearPicard σ fIn Ec (k + 1 + 1) t z - linearPicard σ fIn Ec (k + 1) t z)
            ≤ ENNReal.ofReal (Real.exp (-(lam * t)))
                * (ENNReal.ofReal (max C C2 * M)
                  * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                      * normB G (fun w => linearPicard σ fIn Ec (k + 1) s w - linearPicard σ fIn Ec k s w)) :=
              mul_le_mul_of_nonneg_left
                (hsub.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCa) zero_le)) zero_le
          _ ≤ ENNReal.ofReal (max C C2 * M) * ENNReal.ofReal (K0 * (1 / 2) ^ k)
                * ∫⁻ s in Ioc (0 : ℝ) t,
                  ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (t - s)))) := hws
          _ ≤ ENNReal.ofReal (max C C2 * M) * ENNReal.ofReal (K0 * (1 / 2) ^ k)
                * ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) :=
              mul_le_mul_of_nonneg_left (kernel_rate_integral hlam t) zero_le
          _ = ENNReal.ofReal (max C C2 * M * (K0 * (1 / 2) ^ k)
                * ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) := by
              rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hB)]
          _ ≤ ENNReal.ofReal (K0 * (1 / 2) ^ (k + 1)) := ENNReal.ofReal_le_ofReal hfinal
  -- conclusion: unweighted increments
  intro j t ht
  rw [hKudef]
  have e2 : Real.exp (lam * T) * K0 * (1 / 2) ^ j = Real.exp (lam * T) * (K0 * (1 / 2) ^ j) := by ring
  rw [e2]
  exact unweight hlam0 ht (mul_nonneg hK0 (by positivity)) (hΦ j t ht)

/-- Two `normB` of differences with the roles swapped agree. -/
theorem normB_sub_comm (G : Geometry) (f g : Phase → ℝ) :
    normB G (fun z => f z - g z) = normB G (fun z => g z - f z) := by
  have e : (fun z => g z - f z) = fun z => -(f z - g z) := by
    funext z
    ring
  rw [e, normB_neg_eq]

/-- A quantity dominated by `D (1/2)^j` for every `j` vanishes. -/
theorem zero_of_geom_le {x : ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j : ℕ, x ≤ ENNReal.ofReal (D * (1 / 2) ^ j)) : x = 0 := by
  have ht : Tendsto (fun j : ℕ => D * (1 / 2 : ℝ) ^ j) atTop (𝓝 (D * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul D
  have ht' : Tendsto (fun j : ℕ => ENNReal.ofReal (D * (1 / 2 : ℝ) ^ j)) atTop
      (𝓝 (ENNReal.ofReal (D * 0))) :=
    ENNReal.tendsto_ofReal ht
  have hle : x ≤ ENNReal.ofReal (D * 0) := ge_of_tendsto ht' (Eventually.of_forall h)
  simpa using hle

/-- A vanishing `normB` of a difference gives an a.e. equality on the domain. -/
theorem ae_eq_of_normB_eq_zero (G : Geometry) {f g : Phase → ℝ}
    (h : normB G (fun z => f z - g z) = 0) : f =ᵐ[volume.restrict G.domain] g := by
  have hle : eLpNorm (fun z => f z - g z) 1 (volume.restrict G.domain)
      ≤ normB G (fun z => f z - g z) := by
    unfold normB
    exact self_le_add_right _ _
  have h1 : eLpNorm (fun z => f z - g z) 1 (volume.restrict G.domain) = 0 :=
    le_antisymm (hle.trans h.le) (zero_le)
  have h2 := (eLpNorm_eq_zero_iff one_ne_zero).1 h1
  filter_upwards [h2] with z hz
  simpa [sub_eq_zero] using hz

/-- **Linear existence and uniqueness** (blueprint D3). The field `E` is only bounded on `[0,T]`;
the proof replaces it by the clipped field `clipE T E`, which agrees with `E` on `[0,T]` and has the
same Duhamel map there. -/
theorem linear_exists_unique (G : Geometry) (σ : ℝ) (hσ : 0 < σ) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1)
    (E : ℝ → Pos → Pos) (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) (fIn : Phase → ℝ) (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤) :
    ∃ Bd : ℝ, ∃ h : ℝ → Phase → ℝ, BSolution G T h Bd ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z) ∧
      ∀ (Bd' : ℝ) (h' : ℝ → Phase → ℝ), BSolution G T h' Bd' →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h' t z = duhamel σ fIn E h' t z) →
        ∀ t ∈ Icc (0 : ℝ) T, h' t =ᵐ[volume.restrict G.domain] h t := by
  have hT0 : 0 < T := hT.1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT0.le⟩ 0)
  have hEc : Measurable fun p : ℝ × Pos => clipE T E p.1 p.2 := clipE_measurable T hE
  have hEcper := clipE_periodic G T hEper
  have hEcM := clipE_bound T hM0 hM
  obtain ⟨K0, Ku, hK0, hKu, hP0, hdiff⟩ :=
    picard_diff_bounds G T hT σ hσ hf hper hfin hEc hEcper hM0 hEcM
  have hPm : ∀ n, Measurable (fun p : ℝ × Phase => linearPicard σ fIn (clipE T E) n p.1 p.2) :=
    fun n => linearPicard_measurable σ hf hEc n
  have hPper : ∀ n t, ∀ y ∈ G.periods, ∀ z : Phase,
      linearPicard σ fIn (clipE T E) n t (z.1 + y, z.2) = linearPicard σ fIn (clipE T E) n t z :=
    fun n => linearPicard_periodic G σ hf hper hEcper n
  obtain ⟨h, hh, htail⟩ := geom_limit G T (H := fun n => linearPicard σ fIn (clipE T E) n)
    hPm hPper hKu hK0 hP0 hdiff
  obtain ⟨C, hC0, hCsub⟩ := duhamel_sub_bound G σ hσ
  -- uniform bound on the Picard iterates
  have bdP : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      normB G (linearPicard σ fIn (clipE T E) j t) ≤ ENNReal.ofReal (8 * Ku + K0) := by
    intro j t ht
    have e : linearPicard σ fIn (clipE T E) j t
        = fun z => (linearPicard σ fIn (clipE T E) j t z - h t z) + h t z := by
      funext z
      ring
    have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq : 4 * Ku * (1 / 2) ^ j ≤ 4 * Ku :=
      mul_le_of_le_one_right (by linarith) hp
    calc normB G (linearPicard σ fIn (clipE T E) j t)
        = normB G (fun z => (linearPicard σ fIn (clipE T E) j t z - h t z) + h t z) :=
          congrArg (normB G) e
      _ ≤ normB G (fun z => linearPicard σ fIn (clipE T E) j t z - h t z) + normB G (h t) :=
          normB_add_le' G _ _
      _ = normB G (fun z => h t z - linearPicard σ fIn (clipE T E) j t z) + normB G (h t) := by
          rw [normB_sub_comm G (linearPicard σ fIn (clipE T E) j t) (h t)]
      _ ≤ ENNReal.ofReal (4 * Ku * (1 / 2) ^ j) + ENNReal.ofReal (K0 + 4 * Ku) :=
          add_le_add (htail j t ht) (hh.bound t ht)
      _ = ENNReal.ofReal (4 * Ku * (1 / 2) ^ j + (K0 + 4 * Ku)) :=
          (ENNReal.ofReal_add (by positivity) (by linarith)).symm
      _ ≤ ENNReal.ofReal (8 * Ku + K0) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  -- the fixed-point identity for the Picard limit, with the clipped field
  have hfix : ∀ t ∈ Icc (0 : ℝ) T,
      normB G (fun z => h t z - duhamel σ fIn (clipE T E) h t z) = 0 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
    obtain ⟨C0, hC00, hCs⟩ := duhamel_sub_bound G σ hσ
    have hIlt := lintegral_kernel_lt_top ht'
    set I := ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) with hIdef
    set Lk := I.toReal with hLkdef
    have hLk0 : 0 ≤ Lk := ENNReal.toReal_nonneg
    have hIeq : I = ENNReal.ofReal Lk := (ENNReal.ofReal_toReal hIlt.ne).symm
    have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
    have key : ∀ j : ℕ, normB G (fun z => h t z - duhamel σ fIn (clipE T E) h t z)
        ≤ ENNReal.ofReal ((4 * Ku * (1 / 2) + C * M * (Lk * (4 * Ku))) * (1 / 2) ^ j) := by
      intro j
      have hsplit : normB G (fun z => h t z - duhamel σ fIn (clipE T E) h t z)
          ≤ normB G (fun z => h t z - linearPicard σ fIn (clipE T E) (j + 1) t z)
            + normB G (fun z => linearPicard σ fIn (clipE T E) (j + 1) t z
              - duhamel σ fIn (clipE T E) h t z) := by
        have e : (fun z => h t z - duhamel σ fIn (clipE T E) h t z)
            = fun z => (h t z - linearPicard σ fIn (clipE T E) (j + 1) t z)
              + (linearPicard σ fIn (clipE T E) (j + 1) t z - duhamel σ fIn (clipE T E) h t z) := by
          funext z
          ring
        rw [e]
        exact normB_add_le' G _ _
      have hA1 : normB G (fun z => h t z - linearPicard σ fIn (clipE T E) (j + 1) t z)
          ≤ ENNReal.ofReal (4 * Ku * (1 / 2) ^ (j + 1)) := htail (j + 1) t ht
      have hsP : ∀ s ∈ Ioc (0 : ℝ) t,
          normB G (fun w => linearPicard σ fIn (clipE T E) j s w - h s w)
            ≤ ENNReal.ofReal (4 * Ku * (1 / 2) ^ j) := by
        intro s hs
        rw [normB_sub_comm]
        exact htail j s ⟨hs.1.le, hs.2.trans ht.2⟩
      have hA2 : normB G (fun z => linearPicard σ fIn (clipE T E) (j + 1) t z
            - duhamel σ fIn (clipE T E) h t z)
          ≤ ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                * normB G (fun w => linearPicard σ fIn (clipE T E) j s w - h s w) :=
        hCsub M hM0 T hT fIn (clipE T E) hEc hEcper hEcM (linearPicard σ fIn (clipE T E) j) h
          (linearPicard_measurable σ hf hEc j) hh.meas (hPper j) hh.periodic
          ⟨Real.toNNReal (8 * Ku + K0), fun s hs => bdP j s hs⟩
          ⟨Real.toNNReal (K0 + 4 * Ku), fun s hs => hh.bound s hs⟩ t ht
      have hint : ∫⁻ s in Set.Ioc 0 t,
            ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
              * normB G (fun w => linearPicard σ fIn (clipE T E) j s w - h s w)
          ≤ I * ENNReal.ofReal (4 * Ku * (1 / 2) ^ j) := by
        calc ∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                * normB G (fun w => linearPicard σ fIn (clipE T E) j s w - h s w)
            ≤ ∫⁻ s in Set.Ioc 0 t,
                ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (4 * Ku * (1 / 2) ^ j) :=
              setLIntegral_mono' measurableSet_Ioc
                (fun s hs => mul_le_mul_of_nonneg_left (hsP s hs) zero_le)
          _ = I * ENNReal.ofReal (4 * Ku * (1 / 2) ^ j) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      have hbig : normB G (fun z => h t z - duhamel σ fIn (clipE T E) h t z)
          ≤ ENNReal.ofReal (4 * Ku * (1 / 2) ^ (j + 1))
            + ENNReal.ofReal (C * M * (Lk * (4 * Ku * (1 / 2) ^ j))) := by
        refine hsplit.trans (add_le_add hA1 (hA2.trans ?_))
        calc ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t,
                ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                  * normB G (fun w => linearPicard σ fIn (clipE T E) j s w - h s w)
            ≤ ENNReal.ofReal (C * M) * (I * ENNReal.ofReal (4 * Ku * (1 / 2) ^ j)) :=
              mul_le_mul_of_nonneg_left hint zero_le
          _ = ENNReal.ofReal (C * M * (Lk * (4 * Ku * (1 / 2) ^ j))) := by
              rw [hIeq, ← ENNReal.ofReal_mul hLk0, ← ENNReal.ofReal_mul hCM]
      refine hbig.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    have hD : 0 ≤ 4 * Ku * (1 / 2) + C * M * (Lk * (4 * Ku)) :=
      add_nonneg (mul_nonneg (by linarith) (by norm_num))
        (mul_nonneg hCM (mul_nonneg hLk0 (by linarith)))
    exact zero_of_geom_le hD key
  -- the fixed point with the clipped field, then with the original field
  have hexfix : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z := by
    intro t ht
    have hae := ae_eq_of_normB_eq_zero G (hfix t ht)
    filter_upwards [hae] with z hz
    exact hz.trans (duhamel_clip σ fIn T (E := E) h ht z)
  refine ⟨K0 + 4 * Ku, h, hh, hexfix, ?_⟩
  intro Bd' h' hh' hfix' t ht
  -- a.e. identification of the two Duhamel maps on `[0,T]` (clipped field)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) T,
      normB G (fun z => h' s z - h s z)
        = normB G (fun z => duhamel σ fIn (clipE T E) h' s z - duhamel σ fIn (clipE T E) h s z) := by
    intro s hs
    apply normB_congr_ae
    filter_upwards [hfix' s hs, hexfix s hs] with z h1 h2
    rw [duhamel_clip σ fIn T (E := E) h' hs z, duhamel_clip σ fIn T (E := E) h hs z]
    exact congrArg₂ (· - ·) h1 h2
  have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
  obtain ⟨Cg, hCg⟩ := weighted_gronwall (Real.toNNReal (C * M))
  have hmeasu : Measurable (fun s => normB G (fun z => h' s z - h s z)) :=
    measurable_normB_time (h := fun s z => h' s z - h s z) G (hh'.meas.sub hh.meas)
  have hbdu : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, normB G (fun z => h' s z - h s z) ≤ K := by
    refine ⟨Real.toNNReal Bd' + Real.toNNReal (K0 + 4 * Ku), fun s hs => ?_⟩
    refine (normB_sub_le G (h' s) (h s)).trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add (hh'.bound s hs) (hh.bound s hs)
  have hbd' : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, normB G (h' s) ≤ K :=
    ⟨Real.toNNReal Bd', fun s hs => hh'.bound s hs⟩
  have hbd : ∃ K : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, normB G (h s) ≤ K :=
    ⟨Real.toNNReal (K0 + 4 * Ku), fun s hs => hh.bound s hs⟩
  -- the weighted inequality for the difference
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, normB G (fun z => h' s z - h s z)
      ≤ 0 + ENNReal.ofReal (C * M) * ∫⁻ r in Set.Ioc (0 : ℝ) s,
          ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * normB G (fun z => h' r z - h r z) := by
    intro s hs
    rw [zero_add, hu_eq s hs]
    exact hCsub M hM0 T hT fIn (clipE T E) hEc hEcper hEcM h' h hh'.meas hh.meas
      hh'.periodic hh.periodic hbd' hbd s hs
  have hgron := hCg T hT (fun s => normB G (fun z => h' s z - h s z)) 0 hmeasu hbdu
    (fun s hs => hstep s hs)
  have hzero : normB G (fun z => h' t z - h t z) = 0 := by
    have h0 : normB G (fun z => h' t z - h t z) ≤ 0 := by
      have := hgron t ht
      rw [mul_zero] at this
      exact this
    exact le_antisymm h0 zero_le
  exact ae_eq_of_normB_eq_zero G hzero

end VPFPChaos
