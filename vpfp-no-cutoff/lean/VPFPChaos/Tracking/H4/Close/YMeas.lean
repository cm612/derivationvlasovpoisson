module

public import VPFPChaos.Tracking.H4.Close.YBridge
public import VPFPChaos.Tracking.H4.Close.DAll
public import VPFPChaos.Tracking.H4.H4TransportEnergy
public import VPFPChaos.Tracking.Support.SupportMeas

/-!
# Measurability and boundedness of the levels `Y_l` on `[0,t]`

For every level `l`, the function `s ↦ Y_l(s)` is a power of a parametric integral of the
density of the weighted marginal. The weak claim gives a jointly measurable density `g` with
bounded support, so `Y_l` is measurable on `[0,t]` and bounded there.

Main declaration: `trkH4y_Y_meas_bdd`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The regularising profile is nonnegative. -/
lemma trkH4y_phiA_nonneg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a) (x : Pos) :
    0 ≤ trkH4_phiA φ a x := by
  unfold trkH4_phiA
  have := hφ.nonneg (a⁻¹ • x)
  positivity

/-- The convolution `φ_a * φ_a` is nonnegative. -/
lemma trkH4y_phi2_nonneg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) :
    0 ≤ trkH4_phi2 φ a y :=
  integral_nonneg fun z => mul_nonneg (trkH4y_phiA_nonneg hφ ha _) (trkH4y_phiA_nonneg hφ ha _)

/-- The defect `g` is bounded above by the inverse distance. -/
lemma trkH4y_g_le_inv {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a) (x : Pos) :
    trkH4_g φ a x ≤ ‖x‖⁻¹ := by
  unfold trkH4_g
  have h0 : 0 ≤ ∫ y, ‖x - y‖⁻¹ * trkH4_phi2 φ a y :=
    integral_nonneg fun y => mul_nonneg (by positivity) (trkH4y_phi2_nonneg hφ ha y)
  linarith

/-- On a configuration whose pairs are separated by more than `ε`, `𝔥_k` is at most the kinetic
energy plus `(2/N) k² ε⁻¹`, and it is nonnegative. -/
lemma trkH4y_Hk_bounds {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (z : Fin k → Phase) (hfar : ∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖) :
    0 ≤ trkH4_Hk φ N k z ∧
    trkH4_Hk φ N k z ≤ (∑ i : Fin k, ‖(z i).2‖ ^ 2)
      + (2 / (N : ℝ)) * ((k : ℝ) * (k : ℝ) * ((N : ℝ) ^ (-4 : ℝ))⁻¹) := by
  have ha : 0 < trkH4_a N := VPFPChaos.Tracking.Support.trkSupport_trkH4_a_pos hN
  have hε : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hne : ∀ i j, i ≠ j → (z i).1 - (z j).1 ≠ 0 := by
    intro i j hij h
    have := hfar i j hij
    rw [h, norm_zero] at this
    linarith
  refine ⟨(VPFPChaos.Tracking.H4.trkH4_Hk_ge_kinetic hφ N hN z hne).2, ?_⟩
  have hpair : ∀ i j : Fin k, (if i < j then trkH4_g φ (trkH4_a N) ((z i).1 - (z j).1) else 0)
      ≤ ((N : ℝ) ^ (-4 : ℝ))⁻¹ := by
    intro i j
    by_cases hij : i < j
    · rw [if_pos hij]
      have hne' : i ≠ j := ne_of_lt hij
      have hfar' := hfar i j hne'
      have hg := trkH4y_g_le_inv hφ ha ((z i).1 - (z j).1)
      have hinv : ‖(z i).1 - (z j).1‖⁻¹ ≤ ((N : ℝ) ^ (-4 : ℝ))⁻¹ :=
        inv_anti₀ hε hfar'.le
      linarith
    · rw [if_neg hij]
      exact (inv_pos.2 hε).le
  have hsum : (∑ i : Fin k, ∑ j : Fin k,
      if i < j then trkH4_g φ (trkH4_a N) ((z i).1 - (z j).1) else 0)
      ≤ (k : ℝ) * (k : ℝ) * ((N : ℝ) ^ (-4 : ℝ))⁻¹ := by
    calc (∑ i : Fin k, ∑ j : Fin k,
          if i < j then trkH4_g φ (trkH4_a N) ((z i).1 - (z j).1) else 0)
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, ((N : ℝ) ^ (-4 : ℝ))⁻¹ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = (k : ℝ) * (k : ℝ) * ((N : ℝ) ^ (-4 : ℝ))⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  unfold trkH4_Hk
  have h2 : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsum h2
  linarith

/-- The weight `𝒲_k` is nonnegative. -/
lemma trkH4y_Wcal_nonneg (m : ℝ) (q k : ℕ) (z : Fin k → Phase) : 0 ≤ trkH4_Wcal m q k z := by
  unfold trkH4_Wcal
  exact Finset.prod_nonneg fun i _ => by positivity

/-- The weight `𝒲_k` is continuous. -/
lemma trkH4y_Wcal_continuous (m : ℝ) (q k : ℕ) :
    Continuous (fun z : Fin k → Phase => trkH4_Wcal m q k z) := by
  unfold trkH4_Wcal
  have hrp : ∀ i : Fin k, Continuous (fun z : Fin k → Phase =>
      (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) := fun i =>
    Continuous.rpow (continuous_const.add
      ((continuous_norm.comp (continuous_fst.comp (continuous_apply i))).pow 2))
      continuous_const (fun z => Or.inl (by positivity))
  exact continuous_finsetProd Finset.univ (fun i _ => hrp i)

/-- The level `Y_k` is measurable on `[0,t]` and bounded there, for a weak density `g`. -/
lemma trkH4y_level {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n k : ℕ} (hk : k ≤ n) {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hlam : trkH4_lamODE lam T)
    {g : ℝ → (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)} {M : ℝ} (hK : IsCompact 𝒦)
    (hgm : Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2))
    (hbd : ∀ s z, 0 ≤ g s z ∧ g s z ≤ M)
    (hzr : ∀ s z, (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) → g s z = 0)
    (hkId : ∀ s ∈ Icc (0 : ℝ) t, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = volume.withDensity (fun z => ENNReal.ofReal (g s z))) :
    AEStronglyMeasurable (fun s => trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t s)
        (volume.restrict (Icc 0 t)) ∧
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) t,
      |trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t s| ≤ C := by
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hT0 : 0 ≤ T := ht0.trans htT
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hε : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hNr _
  have hHk : Measurable (fun z : Fin k → Phase => trkH4_Hk φ N k z) :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_Hk_measurable hφ hN k
  have hlamC : ContinuousOn lam (Icc 0 T) := fun s hs =>
    (hlam.2 s hs).continuousAt.continuousWithinAt
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hlamC
  set Lc : ℝ → ℝ := fun s => lam (max 0 (min T s)) with hLc
  have hLc_cont : Continuous Lc := by
    have hcl : Continuous (fun s : ℝ => max (0 : ℝ) (min T s)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hlamC.comp_continuous hcl (fun s => ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩)
  have hLc_eq : ∀ s ∈ Icc (0 : ℝ) T, Lc s = lam s := by
    intro s hs
    simp only [hLc]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  set f : ℝ × (Fin k → Phase) → ℝ := fun p =>
    (Real.exp (Lc p.1 * trkH4_Hk φ N k p.2) * g p.1 p.2) ^ q * trkH4_Wcal m q k p.2 with hf_def
  have hfm : Measurable f := by
    have h1 : Measurable (fun p : ℝ × (Fin k → Phase) => Lc p.1 * trkH4_Hk φ N k p.2) :=
      (hLc_cont.measurable.comp measurable_fst).mul (hHk.comp measurable_snd)
    have h2 : Measurable (fun p : ℝ × (Fin k → Phase) =>
        Real.exp (Lc p.1 * trkH4_Hk φ N k p.2) * g p.1 p.2) :=
      (Real.measurable_exp.comp h1).mul hgm
    exact (h2.pow_const q).mul ((trkH4y_Wcal_continuous m q k).measurable.comp measurable_snd)
  have hF : Measurable (fun s : ℝ => ∫ z, f (s, z)) :=
    (hfm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  -- the density identification
  have hdens_ae : ∀ s ∈ Icc (0 : ℝ) t, ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z = g s z := by
    intro s hs
    have hmeas : Measurable (fun z : Fin k → Phase => ENNReal.ofReal (g s z)) :=
      ENNReal.measurable_ofReal.comp (hgm.comp (measurable_const.prodMk measurable_id))
    have hrn := Measure.rnDeriv_withDensity (volume : Measure (Fin k → Phase)) hmeas
    filter_upwards [hrn] with z hz
    unfold trkH4_hdens
    rw [trkH4y_hk_eq_H2, hkId s hs, hz, ENNReal.toReal_ofReal (hbd s z).1]
  have hYF : ∀ s ∈ Icc (0 : ℝ) t, trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t s
      = (∫ z, f (s, z)) ^ (1 / (q : ℝ)) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    unfold trkH4_Yc
    rw [dif_pos hk]
    unfold trkH4_Y
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hdens_ae s hs] with z hz
    simp only [hf_def, hLc_eq s hsT, hz]
  -- the uniform bounds on the compact set
  have hsumc : Continuous (fun z : Fin k → Phase => ∑ i : Fin k, ‖(z i).2‖ ^ 2) := by
    fun_prop
  obtain ⟨Cv, hCv⟩ := hK.exists_bound_of_continuousOn hsumc.continuousOn
  obtain ⟨Wm, hWm⟩ := hK.exists_bound_of_continuousOn (trkH4y_Wcal_continuous m q k).continuousOn
  set Hb : ℝ := Cv + (2 / (N : ℝ)) * ((k : ℝ) * (k : ℝ) * ((N : ℝ) ^ (-4 : ℝ))⁻¹) with hHb
  set C1 : ℝ := (Real.exp (Λ * Hb) * max M 0) ^ q * max Wm 0 with hC1
  have hC1nn : 0 ≤ C1 := by
    rw [hC1]; positivity
  have hpt : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, 0 ≤ f (s, z) ∧
      f (s, z) ≤ Set.indicator 𝒦 (fun _ => C1) z := by
    intro s hs z
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    by_cases hgood : z ∈ 𝒦 ∧ ∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖
    · obtain ⟨hz𝒦, hfar⟩ := hgood
      obtain ⟨hHk0, hHkb⟩ := trkH4y_Hk_bounds hφ hN z hfar
      have hCvz : ∑ i : Fin k, ‖(z i).2‖ ^ 2 ≤ Cv := by
        have h1 := hCv z hz𝒦
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans h1
      have hHkle : trkH4_Hk φ N k z ≤ Hb := by
        rw [hHb]; linarith
      have hlam0 : 0 < Lc s := by rw [hLc_eq s hsT]; exact hlam.1 s hsT
      have hlamle : Lc s ≤ Λ := by
        rw [hLc_eq s hsT]
        have h1 := hΛ s hsT
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans h1
      have hΛ0 : 0 ≤ Λ := hlam0.le.trans hlamle
      have hexp : Real.exp (Lc s * trkH4_Hk φ N k z) ≤ Real.exp (Λ * Hb) :=
        Real.exp_le_exp.2 (mul_le_mul hlamle hHkle hHk0 hΛ0)
      have hg0 := (hbd s z).1
      have hgM : g s z ≤ max M 0 := le_max_of_le_left (hbd s z).2
      have hprod0 : 0 ≤ Real.exp (Lc s * trkH4_Hk φ N k z) * g s z :=
        mul_nonneg (Real.exp_pos _).le hg0
      have hprod : Real.exp (Lc s * trkH4_Hk φ N k z) * g s z ≤ Real.exp (Λ * Hb) * max M 0 :=
        mul_le_mul hexp hgM hg0 (Real.exp_pos _).le
      have hpow : (Real.exp (Lc s * trkH4_Hk φ N k z) * g s z) ^ q
          ≤ (Real.exp (Λ * Hb) * max M 0) ^ q := pow_le_pow_left₀ hprod0 hprod q
      have hW0 : 0 ≤ trkH4_Wcal m q k z := trkH4y_Wcal_nonneg m q k z
      have hWle : trkH4_Wcal m q k z ≤ max Wm 0 := by
        have h1 := hWm z hz𝒦
        rw [Real.norm_eq_abs] at h1
        exact le_max_of_le_left ((le_abs_self _).trans h1)
      have hf0 : 0 ≤ f (s, z) := mul_nonneg (pow_nonneg hprod0 q) hW0
      have hfle : f (s, z) ≤ C1 :=
        mul_le_mul hpow hWle hW0 (pow_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) q)
      rw [Set.indicator_of_mem hz𝒦]
      exact ⟨hf0, hfle⟩
    · have hzero : g s z = 0 := by
        apply hzr s z
        by_cases hz𝒦 : z ∈ 𝒦
        · right
          rcases not_and_or.1 hgood with h | h
          · exact absurd hz𝒦 h
          · push_neg at h
            exact h
        · exact Or.inl hz𝒦
      have hfz : f (s, z) = 0 := by
        simp only [hf_def, hzero, mul_zero, zero_pow (by omega : q ≠ 0), zero_mul]
      have hind0 : 0 ≤ Set.indicator 𝒦 (fun _ => C1) z :=
        Set.indicator_nonneg (fun _ _ => hC1nn) z
      rw [hfz]
      exact ⟨le_refl _, hind0⟩
  have hint_ind : Integrable (Set.indicator 𝒦 (fun _ : Fin k → Phase => C1)) volume :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have hFb : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ ∫ z, f (s, z) ∧
      ∫ z, f (s, z) ≤ C1 * (volume 𝒦).toReal := by
    intro s hs
    have hmeas_z : Measurable (fun z : Fin k → Phase => f (s, z)) :=
      hfm.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun z : Fin k → Phase => f (s, z)) volume :=
      hint_ind.mono' hmeas_z.aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpt s hs z).1]
          exact (hpt s hs z).2)
    have hnn : 0 ≤ ∫ z, f (s, z) :=
      integral_nonneg fun z => (hpt s hs z).1
    refine ⟨hnn, ?_⟩
    calc ∫ z, f (s, z) ≤ ∫ z, Set.indicator 𝒦 (fun _ => C1) z :=
          integral_mono hint hint_ind fun z => (hpt s hs z).2
      _ = C1 * (volume 𝒦).toReal := by
          rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_comm]
          rfl
  refine ⟨?_, (C1 * (volume 𝒦).toReal) ^ (1 / (q : ℝ)), ?_⟩
  · have hmeasY : AEStronglyMeasurable (fun s => (∫ z, f (s, z)) ^ (1 / (q : ℝ)))
        (volume.restrict (Icc 0 t)) :=
      ((hF.pow_const (1 / (q : ℝ))).aestronglyMeasurable)
    exact hmeasY.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hYF s hs).symm)
  · intro s hs
    rw [hYF s hs]
    obtain ⟨h0, hle⟩ := hFb s hs
    have hpow0 : 0 ≤ (∫ z, f (s, z)) ^ (1 / (q : ℝ)) := Real.rpow_nonneg h0 _
    rw [abs_of_nonneg hpow0]
    exact Real.rpow_le_rpow h0 hle (by positivity)

/-- An H2 mollifier is an H4 mollifier. -/
lemma trkH4y_mollifier_ofH2 {φ : Pos → ℝ} (h : trkH2_Mollifier φ) : trkH4_Mollifier φ :=
  ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- **Measurability and boundedness of the levels.** For every level `l ≤ n` under the
hypotheses of the weak claim, `s ↦ Y_l(s)` is a.e. strongly measurable on `[0,t]` and bounded
there. -/
theorem trkH4y_Y_meas_bdd {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {b M0 L0 : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    (hL0 : 2 * b + 1 < L0) {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ} (hC₀ : 0 < C₀')
    (hRef : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hn1 : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH2_Backward ν t E u Gfun)
    {α : ℝ} (hα : α = 0 ∨ α = (trkH2_a N) ^ 2 ∨ α = -((trkH2_a N) ^ 2))
    {lam : ℝ → ℝ} (hlam : trkH4_lamODE lam T) {q : ℕ} (hq : 1 ≤ q) :
    ∀ l : ℕ, l ≤ n →
      AEStronglyMeasurable (fun s => trkH4_Yc φ m N b M0 T E l q α u Gfun mfun fIn W Z lam t s)
          (volume.restrict (Icc 0 t)) ∧
      ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) t,
        |trkH4_Yc φ m N b M0 T E l q α u Gfun mfun fIn W Z lam t s| ≤ C := by
  intro l hl
  obtain ⟨g, S, J, 𝒦, M, hK, hgm, _, _, hbd_all, hzr_all, hkId, _, _, _⟩ :=
    trkH4d_weakClaim T C0 m κ hT hm hκ φ hφ b M0 hb hM0 L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀
      hRef n hn1 hn2 Z hZ t ht u Gfun mfun hB l hl α hα
  have hbd : ∀ s z, 0 ≤ g s z ∧ g s z ≤ M := fun s z =>
    ⟨(hbd_all s z).1, (hbd_all s z).2.1⟩
  have hzr : ∀ s z, (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) →
      g s z = 0 := fun s z hz => (hzr_all s z hz).1
  exact trkH4y_level (trkH4y_mollifier_ofH2 hφ) (by omega : 1 ≤ N) hl hq ht hlam hK hgm hbd hzr hkId

end VPFPChaos.Tracking.H4.Close
