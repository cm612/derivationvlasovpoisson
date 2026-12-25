module
public import RepulsiveChaos.Long.Group.Velocity
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Fast.Metric.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (GO4) Measure domination from a pointwise bound on the filter. -/
theorem withDensity_dominated {α : Type*} [MeasurableSpace α] (μ : Measure α) {F S : Set α}
    (hF : MeasurableSet F) (hS : MeasurableSet S) (hFS : F ⊆ S) (g f : α → ℝ≥0∞) {c0 : ℝ≥0∞}
    (hc0 : c0 ≠ 0) (hc0' : c0 ≠ ⊤) (hgf : ∀ x ∈ F, g x ≤ c0 * f x) (m : Measure α) (c : ℝ≥0∞)
    (hc : c0 ≤ c) (hm : m = c⁻¹ • (μ.restrict F).withDensity g) :
    m ≤ (μ.restrict S).withDensity f := by
  subst hm
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul]
  have hcne : c ≠ 0 := by
    intro h
    apply hc0
    exact le_antisymm (h ▸ hc) (by simp)
  have hkey : c⁻¹ * c0 ≤ 1 := by
    by_cases hctop : c = ⊤
    · rw [hctop, ENNReal.inv_top, zero_mul]; exact by simp
    · calc c⁻¹ * c0 ≤ c⁻¹ * c := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel hcne hctop
  have h1 : (∫⁻ x in s, g x ∂(μ.restrict F)) ≤ ∫⁻ x in s, c0 * f x ∂(μ.restrict F) := by
    apply lintegral_mono_ae
    exact (ae_restrict_of_ae (ae_restrict_mem hF)).mono (fun x hx => hgf x hx)
  have h2 : (∫⁻ x in s, c0 * f x ∂(μ.restrict F)) = c0 * ∫⁻ x in s, f x ∂(μ.restrict F) :=
    lintegral_const_mul' _ _ hc0'
  have h3 : (∫⁻ x in s, f x ∂(μ.restrict F)) ≤ ∫⁻ x in s, f x ∂(μ.restrict S) :=
    lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono hFS le_rfl)) le_rfl
  calc c⁻¹ * (∫⁻ x in s, g x ∂(μ.restrict F))
      ≤ c⁻¹ * (c0 * ∫⁻ x in s, f x ∂(μ.restrict F)) :=
        by gcongr; exact h1.trans (le_of_eq h2)
    _ = (c⁻¹ * c0) * ∫⁻ x in s, f x ∂(μ.restrict F) := (mul_assoc _ _ _).symm
    _ ≤ 1 * ∫⁻ x in s, f x ∂(μ.restrict S) := mul_le_mul' hkey h3
    _ = ∫⁻ x in s, f x ∂(μ.restrict S) := one_mul _

/-- The rpow core of GO1: for `0 < r`, `(1+r)^{-3} ≤ min(r^{1-σ}, r^{-2}) / r`. -/
theorem rpow_core_bound (σ r : ℝ) (hσ : 0 < σ) (hσ' : σ < 1/2) (hr : 0 < r) :
    (1 + r) ^ (-3:ℝ) ≤ min (r ^ (1 - σ)) (r ^ (-2:ℝ)) / r := by
  have hrr : r ≤ 1 + r := by linarith
  have hA3 : (1 + r) ^ (-3:ℝ) ≤ r ^ (-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr hrr (by norm_num)
  have hr3 : r ^ (-3:ℝ) * r = r ^ (-2:ℝ) := by
    have : r ^ (-3:ℝ) * r = r ^ ((-3:ℝ) + 1) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    rw [this]; norm_num
  have hAs : (1 + r) ^ (-3:ℝ) ≤ r ^ (-σ) := by
    rcases le_total r 1 with h1 | h1
    · have : (1 + r) ^ (-3:ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h2 : 1 ≤ r ^ (-σ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h1 (by linarith)
      linarith
    · have h2 : r ^ (-3:ℝ) ≤ r ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      linarith
  have hs1 : r ^ (-σ) * r = r ^ (1 - σ) := by
    have : r ^ (-σ) * r = r ^ (-σ + 1) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    rw [this]; congr 1; ring
  rw [le_div_iff₀ hr]
  apply le_min
  · calc (1 + r) ^ (-3:ℝ) * r ≤ r ^ (-σ) * r := mul_le_mul_of_nonneg_right hAs hr.le
      _ = r ^ (1 - σ) := hs1
  · calc (1 + r) ^ (-3:ℝ) * r ≤ r ^ (-3:ℝ) * r := mul_le_mul_of_nonneg_right hA3 hr.le
      _ = r ^ (-2:ℝ) := hr3

/-- (GO1) Marked weight domination; needs `0 ≤ p.lam` (blueprint, after `hσ'`). -/
theorem markedWeight_ge {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hσ : 0 < p.sigma) (hσ' : p.sigma < 1/2) (hlam : 0 ≤ p.lam)
    (H τ : ℝ) (i l : Fin n) (hW : ‖scaledW a H τ i l‖ ≤ 3) (hr : i ≠ l → 0 < scaledR a H τ i l) :
    ell p H * (1 + scaledR a H τ i l) ^ (-3 : ℝ) ≤ ProfileFamily.Cg * markedWeight p a H τ i l := by
  by_cases hil : i = l
  · subst hil
    have h0 : scaledR a H τ i i = 0 := by simp [scaledR, relR, relX]
    simp [markedWeight, h0]
    have hell : 0 ≤ ell p H := by unfold ell; exact div_nonneg hlam (sq_nonneg H)
    nlinarith [ProfileFamily.one_le (self := ‹ProfileFamily›)]
  · have hr' := hr hil
    have key := mul_le_mul_of_nonneg_left (rpow_core_bound p.sigma (scaledR a H τ i l) hσ hσ' hr')
      (div_nonneg hlam (sq_nonneg H) : (0:ℝ) ≤ p.lam / H ^ 2)
    simp only [markedWeight, hil, hW, if_false, if_true, ite_false, ite_true]
    have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
    have hF := env_le_dimForce hσ (by linarith) hlam (hr' : 0 < scaledR a H τ i l)
    have hF' : p.lam * min (scaledR a H τ i l ^ (1 - p.sigma)) (scaledR a H τ i l ^ (-2:ℝ)) ≤
        ProfileFamily.Cg * dimForce p (scaledR a H τ i l) := by
      have := mul_le_mul_of_nonneg_left hF hCg.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCg.ne', one_mul] at this
    have hr0 := hr'
    have e : p.lam / H ^ 2 * (min (scaledR a H τ i l ^ (1 - p.sigma)) (scaledR a H τ i l ^ (-2:ℝ))
        / scaledR a H τ i l)
        = p.lam * min (scaledR a H τ i l ^ (1 - p.sigma)) (scaledR a H τ i l ^ (-2:ℝ))
          / H ^ 2 / scaledR a H τ i l := by ring
    have h2 : p.lam / H ^ 2 * (min (scaledR a H τ i l ^ (1 - p.sigma)) (scaledR a H τ i l ^ (-2:ℝ))
        / scaledR a H τ i l) ≤ ProfileFamily.Cg * dimForce p (scaledR a H τ i l) / H ^ 2 / scaledR a H τ i l := by
      rw [e]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hF' (sq_nonneg _)) hr0.le
    unfold ell scaledForce
    calc _ ≤ _ := key
      _ ≤ _ := h2
      _ = _ := by ring


/-- (GO-mass) Every tent point of a group carries normalisation mass at least `5κ`. -/
theorem tent_point_mass (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ q, observations p a H s (fam.centre q).time (fam.centre q).anchor
        {y | scaledR a H y.1 (fam.centre q).anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa) →
    ∀ K ∈ groupKeys p a H s fam, ∀ z ∈ groupTentPoints p a H s fam K,
      ENNReal.ofReal (5*obsKappa) ≤
        observations p a H s z.2 z.1 (observationFilter p a H s z.2 c z.1) := by
  obtain ⟨N₀, hN⟩ := observation_normalization D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨N₀, fun {n} p a hfix hN0 hsd H s rho hspeed hs0 hrho fam hfam hball K hK z hz => ?_⟩
  have hkey : ∀ q' : Fin fam.count, ∀ τ ∈ Icc (fam.centre q').passage.1 (fam.centre q').passage.2,
      observations p a H s τ (fam.centre q').anchor
        {y | scaledR a H y.1 (fam.centre q').anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa →
      ENNReal.ofReal (5*obsKappa) ≤
        observations p a H s τ (fam.centre q').anchor
          (observationFilter p a H s τ c (fam.centre q').anchor) := by
    intro q' τ hτ hb
    obtain ⟨hlt', hret', hlong', hclean', -⟩ := hfam.2.1 q'
    exact (hN p a hfix hN0 hsd H s rho hspeed hs0 hrho _ _ _ hlt' hret' hlong' hclean' τ hτ hb).1
  unfold groupTentPoints at hz
  obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hzq
  show ENNReal.ofReal (5*obsKappa) ≤ observations p a H s t (fam.centre q).anchor
    (observationFilter p a H s t c (fam.centre q).anchor)
  obtain ⟨-, -, -, -, hmemq⟩ := hfam.2.1 q
  unfold centreTimes at ht
  rcases hprev : (fam.centre q).previous with _ | t'
  · simp only [hprev, Finset.mem_singleton] at ht
    rw [ht]
    exact hkey q _ hmemq (hball q)
  · simp only [hprev, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht
    · rw [ht]
      exact hkey q _ hmemq (hball q)
    · obtain ⟨hltq, hretq, hlongq, hcleanq, -⟩ := hfam.2.1 q
      obtain ⟨m, -, seq, -, hsame, hfirst, -, hstep⟩ :=
        hfam.2.2 _ _ _ hltq hretq hlongq hcleanq
      obtain ⟨r0, hr0⟩ := (hsame q).1 ⟨rfl, rfl, rfl⟩
      have hr0ne : r0.val ≠ 0 := by
        intro h0
        have h1 := (hfirst r0 h0).2
        rw [hr0, hprev] at h1
        simp at h1
      obtain ⟨r, hr⟩ : ∃ r : Fin m, r.val + 1 = r0.val :=
        ⟨⟨r0.val - 1, by have := r0.isLt; omega⟩, by show r0.val - 1 + 1 = r0.val; omega⟩
      obtain ⟨-, -, hprevEq⟩ := hstep r r0 hr.symm
      rw [hr0, hprev] at hprevEq
      have htt : t' = (fam.centre (seq r)).time := Option.some.inj hprevEq
      obtain ⟨hana, -, hpas⟩ := (hsame (seq r)).2 ⟨r, rfl⟩
      obtain ⟨-, -, -, -, hm2⟩ := hfam.2.1 (seq r)
      have hmem'' : t' ∈ Icc (fam.centre (seq r)).passage.1 (fam.centre (seq r)).passage.2 := by
        rw [htt]; exact hm2
      have hfin := hkey (seq r) t' hmem'' (by rw [htt]; exact hball (seq r))
      rw [hana] at hfin
      rw [ht]
      exact hfin


/-- (GO2) Support: the observation filter of a tent point lies in the interior of its group.
`LongData` (blueprint abbreviation) is written out. -/
theorem observer_support_interior (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ z ∈ groupTentPoints p a H s fam K,
        observationFilter p a H s z.2 c z.1 ⊆ groupInterior p a H s fam K ×ˢ univ := by
  refine ⟨2, fun {n} p a hfix hN full H s rho hL fam hfam K hK z hz => ?_⟩
  obtain ⟨hsd, -, hspeed, hs0, -, -⟩ := hL
  obtain ⟨hbase, hlo1, hhi1, hlo3, hhi3, hsub0⟩ :=
    group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  have hh : 0 < tentHeight p a H s z.2 z.1 := tentHeight_pos p a hsd H s hspeed hs0 z.2 z.1
  have hlo_le : groupLo p a H s fam K ≤ z.2 - tentHeight p a H s z.2 z.1 := by
    have hmem : z.2 - tentHeight p a H s z.2 z.1 ∈ groupBase p a H s fam K := by
      unfold groupBase
      exact Set.mem_iUnion₂.2 ⟨z, hz, ⟨le_refl _, by linarith⟩⟩
    rw [hbase] at hmem
    exact hmem.1
  have hhi_ge : z.2 + tentHeight p a H s z.2 z.1 ≤ groupHi p a H s fam K := by
    have hmem : z.2 + tentHeight p a H s z.2 z.1 ∈ groupBase p a H s fam K := by
      unfold groupBase
      exact Set.mem_iUnion₂.2 ⟨z, hz, ⟨by linarith, le_refl _⟩⟩
    rw [hbase] at hmem
    exact hmem.2
  have hN' : (2:ℝ) ≤ p.N := by exact_mod_cast hN
  have hlog : 0 < logScale p.N := by
    unfold logScale
    exact Real.log_pos (by linarith)
  have hL2 : 0 < (logScale p.N)^2 := by positivity
  intro y hy
  refine ⟨?_, Set.mem_univ _⟩
  have htent := hy.2.2.1
  unfold tent at htent
  have hX : (logScale p.N)^2 ≤ tentHeight p a H s z.2 z.1 - |y.1 - z.2| := by
    rcases le_max_iff.1 htent with h1 | h1
    · linarith
    · exact h1
  have hab := abs_le.1 (show |y.1 - z.2| ≤ tentHeight p a H s z.2 z.1 - (logScale p.N)^2 by linarith)
  unfold groupInterior
  rw [Set.mem_Icc]
  constructor <;> linarith [hab.1, hab.2]


/-- Triangle inequality for `scaledR`. -/
theorem scaledR_triangle_obs {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j l : Fin n) :
    scaledR a H τ i l ≤ scaledR a H τ i j + scaledR a H τ j l := by
  unfold scaledR relR relX
  calc ‖a.x (τ/H) i - a.x (τ/H) l‖
      = ‖(a.x (τ/H) i - a.x (τ/H) j) + (a.x (τ/H) j - a.x (τ/H) l)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

/-- Comparison of the density factors at the anchor and at the label. -/
theorem obs_rpow_compare (r1 r2 C : ℝ) (hC : 0 ≤ C) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (h : r1 ≤ C + r2) :
    (1 + r2) ^ (-3:ℝ) ≤ (1 + C) ^ 3 * (1 + r1) ^ (-3:ℝ) := by
  have hx : 0 < 1 + r1 := by linarith
  have hy : 1 + r1 ≤ (1 + C) * (1 + r2) := by nlinarith [mul_nonneg hC hr2]
  have h1 : ((1 + C) * (1 + r2)) ^ (-3:ℝ) ≤ (1 + r1) ^ (-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx hy (by norm_num)
  have h2 : ((1 + C) * (1 + r2)) ^ (-3:ℝ) = (1 + C) ^ (-3:ℝ) * (1 + r2) ^ (-3:ℝ) :=
    Real.mul_rpow (by linarith) (by linarith)
  rw [h2] at h1
  have hQ := rpow_three_inv_mul C hC
  have key : (1 + C) ^ 3 * ((1 + C) ^ (-3:ℝ) * (1 + r2) ^ (-3:ℝ)) = (1 + r2) ^ (-3:ℝ) := by
    linear_combination (1 + r2) ^ (-3:ℝ) * hQ
  calc (1 + r2) ^ (-3:ℝ) = (1 + C) ^ 3 * ((1 + C) ^ (-3:ℝ) * (1 + r2) ^ (-3:ℝ)) := key.symm
    _ ≤ (1 + C) ^ 3 * (1 + r1) ^ (-3:ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Arithmetic of the pointwise density bound. -/
theorem obs_pointwise_arith (E T X Y M U η Q : ℝ) (hE : 0 ≤ E) (hT0 : 0 ≤ T)
    (hTU : T ≤ 21/10 * U) (hX0 : 0 ≤ X) (hXY : X ≤ Q * Y) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hEY : E * Y ≤ M / η) :
    E * T * X ≤ 21/10 * Q * U / η * M := by
  calc E * T * X ≤ E * (21/10 * U) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTU hE) hX0
    _ ≤ E * (21/10 * U) * (Q * Y) := mul_le_mul_of_nonneg_left hXY (mul_nonneg hE (mul_nonneg (by norm_num) hU))
    _ = (21/10 * Q * U) * (E * Y) := by ring
    _ ≤ (21/10 * Q * U) * (M / η) := mul_le_mul_of_nonneg_left hEY (mul_nonneg (mul_nonneg (by norm_num) hQ) hU)
    _ = 21/10 * Q * U / η * M := by ring

/-- (GO3) Pointwise density bound on the filter. -/
theorem observer_density_pointwise (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ K ∈ groupKeys p a H s fam, ∀ z ∈ groupTentPoints p a H s fam K,
    ∀ i ∈ groupLabels p a H s fam K,
    ∀ y ∈ observationFilter p a H s z.2 c z.1, y.1 ∈ groupInterior p a H s fam K →
          ell p H / tentEta p * tent z.2 (tentHeight p a H s z.2 z.1) y.1 *
              (1 + scaledR a H y.1 z.1 y.2) ^ (-3 : ℝ) ≤
            C * heightUnit K.scale / tentEta p * markedWeight p a H y.1 i y.2 := by
  obtain ⟨C6, hC6, N6, h6⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  have hCgp : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  refine ⟨ProfileFamily.Cg * (21/10 * (1 + C6) ^ 3), mul_pos hCgp (mul_pos (by norm_num) (pow_pos (by linarith) 3)),
    max (max N6 2) ⌈Real.exp (C6 + 1)⌉₊, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK z hz i hi y hy hyI
  obtain ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩ := hL
  have hN6 : N6 ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNe : ⌈Real.exp (C6 + 1)⌉₊ ≤ p.N := le_trans (le_max_right _ _) hN
  have hexp : Real.exp (C6 + 1) ≤ (p.N:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNe)
  have hN2r : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hv := hsd.valid
  unfold StressParams.Valid at hv
  obtain ⟨-, -, -, -, -, -, -, hlamP, -, -, -⟩ := hv
  have hlam : 0 ≤ p.lam := hlamP.le
  have hσp : 0 < p.sigma := by rw [hfix.2.2.1]; exact hσ
  have hσp' : p.sigma < 1/2 := by rw [hfix.2.2.1]; exact hσ'
  have hlogN : C6 + 1 ≤ logScale p.N := by
    unfold logScale
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at h1
    have h2 : Real.log (p.N:ℝ) ≤ Real.log (2 * p.N) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hL2 : C6 + 1 ≤ (logScale p.N)^2 := by nlinarith
  obtain ⟨hbase, hlo1, hhi1, hlo3, hhi3, hsub0⟩ :=
    group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  obtain ⟨-, -, -⟩ := (⟨(), (), ()⟩ : Unit × Unit × Unit)
  have hyI' := hyI
  unfold groupInterior at hyI'
  obtain ⟨hy1, hy2⟩ := hyI'
  have hyB : y.1 ∈ groupBase p a H s fam K := by
    rw [hbase]; exact ⟨by linarith, by linarith⟩
  have hyS : y.1 ∈ Icc 0 (H * s) := hsub0 ⟨by linarith, by linarith⟩
  have hdep : C6 + 1 ≤ groupDepth p a H s fam K y.1 := by
    show C6 + 1 ≤ min (y.1 - groupLo p a H s fam K) (groupHi p a H s fam K - y.1)
    exact le_min (by linarith) (by linarith)
  have hdep0 : 0 ≤ groupDepth p a H s fam K y.1 := by linarith
  obtain ⟨-, h9, h21⟩ := group_tent_point_bounds p a hsd H s rho hspeed hs0 fam hfam K z hz
  have hh0 : 0 < tentHeight p a H s z.2 z.1 := tentHeight_pos p a hsd H s hspeed hs0 z.2 z.1
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hAL : z.1 ∈ groupLabels p a H s fam K := tent_anchor_label p a H s fam K z hz
  -- pair bound of the label against the anchor
  have hpairA := h6 p a hfix hN6 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK
    i hi z.1 hAL y.1 hyB
  have hrA : scaledR a H y.1 i z.1 ≤ C6 := by
    have := mul_nonneg hdep0 (norm_nonneg (scaledW a H y.1 i z.1))
    linarith
  have hWA : ‖scaledW a H y.1 i z.1‖ ≤ 1 := by
    have hn := norm_nonneg (scaledW a H y.1 i z.1)
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon.le hdep0, scaledR_nonneg a H y.1 i z.1, hpairA, hdep]
  obtain ⟨-, -, -, hWAL, hRad⟩ := hy
  have hW3 : ‖scaledW a H y.1 i y.2‖ ≤ 3 := by
    rw [scaledW_tri a H y.1 i z.1 y.2]
    linarith [norm_add_le (scaledW a H y.1 i z.1) (scaledW a H y.1 z.1 y.2)]
  have hr : i ≠ y.2 → 0 < scaledR a H y.1 i y.2 :=
    fun hne => StressChord.scaledR_pos_of_mem hsd hspeed hs0 hne hyS
  have hmark := markedWeight_ge p a hσp hσp' hlam H y.1 i y.2 hW3 hr
  have hr1 : 0 ≤ scaledR a H y.1 i y.2 := scaledR_nonneg a H y.1 i y.2
  have hr2 : 0 ≤ scaledR a H y.1 z.1 y.2 := scaledR_nonneg a H y.1 z.1 y.2
  have hcomp := obs_rpow_compare (scaledR a H y.1 i y.2) (scaledR a H y.1 z.1 y.2) C6 hC6.le hr1 hr2
    (by linarith [scaledR_triangle_obs a H y.1 i z.1 y.2])
  have hT : 0 ≤ tent z.2 (tentHeight p a H s z.2 z.1) y.1 := by
    unfold tent; exact le_max_left _ _
  have hTU : tent z.2 (tentHeight p a H s z.2 z.1) y.1 ≤ 21/10 * heightUnit K.scale := by
    unfold tent
    apply max_le
    · linarith
    · linarith [abs_nonneg (y.1 - z.2)]
  have hηpos : 0 < tentEta p := tentEta_pos hsd
  have hEY : ell p H / tentEta p * (1 + scaledR a H y.1 i y.2) ^ (-3:ℝ) ≤
      (ProfileFamily.Cg * markedWeight p a H y.1 i y.2) / tentEta p := by
    calc ell p H / tentEta p * (1 + scaledR a H y.1 i y.2) ^ (-3:ℝ)
        = (ell p H * (1 + scaledR a H y.1 i y.2) ^ (-3:ℝ)) * (tentEta p)⁻¹ := by ring
      _ ≤ (ProfileFamily.Cg * markedWeight p a H y.1 i y.2) * (tentEta p)⁻¹ :=
          mul_le_mul_of_nonneg_right hmark (inv_nonneg.2 hηpos.le)
      _ = (ProfileFamily.Cg * markedWeight p a H y.1 i y.2) / tentEta p := by ring
  have hEnn : 0 ≤ ell p H / tentEta p :=
    div_nonneg (by unfold ell; exact div_nonneg hlam (sq_nonneg H)) hηpos.le
  have hX0 : 0 ≤ (1 + scaledR a H y.1 z.1 y.2) ^ (-3:ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hfin := obs_pointwise_arith _ _ _ _ _ _ _ _ hEnn hT hTU hX0 hcomp
    (pow_nonneg (by linarith) 3) hU.le hEY
  refine hfin.trans (le_of_eq ?_)
  ring

end RepulsiveChaos
