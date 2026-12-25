module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_large`: deterministic pair counts (brief item (2); prefix `lgb_`)

* `lgb_force_le`: the physical force is bounded by `2 ε^{-2}` (the cutoff profile is bounded).
* `lgb_cross`: a pair whose distance comes within `r` at a time `u` either is within `2r` at time `0`,
  or its integrated relative speed on `{‖d‖ ≤ 2r}` is at least `r` (last exit time from `2r`).
* `lgb_count`: `trjPairCount Z 0 te r` is bounded by the initial pair count at radius `2r` plus
  `r⁻¹` times the time integral of the weighted pair count at radius `2r`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma lgb_coreProfile_le {ζ : ℝ → ℝ} (hζ : ChaosF.Cutoff ζ) {r : ℝ} (hr : 0 ≤ r) :
    |ChaosF.coreProfile ζ r| ≤ 2 := by
  have hσ : 0 ≤ 1 - ChaosF.sigmaStar := by unfold ChaosF.sigmaStar ChaosF.eta; norm_num
  obtain ⟨hz0, hz1⟩ := hζ.mem_Icc r hr
  have hA : 0 ≤ r ^ (1 - ChaosF.sigmaStar) := Real.rpow_nonneg hr _
  have hB : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr _
  unfold ChaosF.coreProfile
  rcases le_total r (3 / 4) with h1 | h1
  · have hz := hζ.one_of_le r hr h1
    rw [hz]
    have h2 : r ^ (1 - ChaosF.sigmaStar) ≤ 1 := Real.rpow_le_one hr (by linarith) hσ
    rw [abs_le]; constructor <;> nlinarith
  · rcases le_total 1 r with h2 | h2
    · have hz := hζ.zero_of_ge r h2
      rw [hz]
      have h3 : r ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
      rw [abs_le]; constructor <;> nlinarith
    · have hB' : r ^ (-2 : ℝ) ≤ (16 / 9 : ℝ) := by
        have h3 : r ^ (-2 : ℝ) ≤ (3 / 4 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
        have h4 : (3 / 4 : ℝ) ^ (-2 : ℝ) = 16 / 9 := by norm_num
        linarith
      have h3 : r ^ (1 - ChaosF.sigmaStar) ≤ 1 := Real.rpow_le_one hr h2 hσ
      rw [abs_le]; constructor
      · nlinarith [mul_nonneg hz0 hA, mul_nonneg (sub_nonneg.2 hz1) hB]
      · nlinarith [mul_nonneg hz0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hB')]

lemma lgb_coreForce_le {ζ : ℝ → ℝ} (hζ : ChaosF.Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖ChaosF.coreForce ζ ε x‖ ≤ 2 * ε ^ (-2 : ℝ) := by
  unfold ChaosF.coreForce
  split_ifs with hx
  · rw [norm_zero]; positivity
  · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hpos : 0 ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε.le _
    have hb := lgb_coreProfile_le hζ (r := ‖x‖ / ε) (div_nonneg (norm_nonneg _) hε.le)
    have hinv : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ hx0
    rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, hinv,
      mul_one]
    linarith [mul_le_mul_of_nonneg_left hb hpos]

lemma lgb_force_le {ζ : ℝ → ℝ} (hζ : ChaosF.Cutoff ζ) {N : ℕ} {ε : ℝ} (hε : 0 < ε) (Z : Config N)
    (i : Fin N) :
    ‖CoulombCutoff.particleForce (ChaosF.coreForce ζ ε) Z i‖ ≤ 2 * ε ^ (-2 : ℝ) := by
  unfold CoulombCutoff.particleForce
  have hNpos : 0 < N := i.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hc : 0 ≤ 2 * ε ^ (-2 : ℝ) := by positivity
  have hsum : ‖∑ j ∈ univ.erase i, ChaosF.coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤
      ((univ.erase i).card : ℝ) * (2 * ε ^ (-2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (univ.erase i) (fun j => ‖ChaosF.coreForce ζ ε ((Z i).1 - (Z j).1)‖)
      (2 * ε ^ (-2 : ℝ)) (fun j _ => lgb_coreForce_le hζ hε _)
    simpa [nsmul_eq_mul] using this
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hsum
  have hcard : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le N 1)
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ univ.erase i, ChaosF.coreForce ζ ε ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * (((N - 1 : ℕ) : ℝ) * (2 * ε ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * ε ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hc) (by positivity)
    _ = 2 * ε ^ (-2 : ℝ) := by
        have : (N : ℝ) ≠ 0 := by positivity
        field_simp

lemma lgb_eps_sq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (ChaosF.coreRadius β N) ^ (-2 : ℝ) ≤ (N : ℝ) ^ 2 := by
  unfold ChaosF.coreRadius
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ N := by linarith
  rw [← Real.rpow_mul h0]
  calc (N : ℝ) ^ (-β * (-2)) ≤ (N : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (N : ℝ) ^ 2 := Real.rpow_two _

lemma lgb_fst_hasDeriv {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} {Z : ℝ → Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => (Z s i).1) (Z t i).2 t :=
  ((hasDerivAt_pi.1 (hZ t)) i).fst

lemma lgb_vel_cont {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} {Z : ℝ → Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) (i : Fin N) :
    Continuous (fun s => (Z s i).2) :=
  continuous_iff_continuousAt.2 fun t => ((hasDerivAt_pi.1 (hZ t)) i).continuousAt.snd

lemma lgb_ind_int {d : ℝ → Pos} {g : ℝ → ℝ} (hdc : Continuous d) (hg : Continuous g) (ρ te : ℝ) :
    IntervalIntegrable (fun s => if ‖d s‖ ≤ ρ then g s else 0) volume 0 te := by
  refine IntervalIntegrable.mono_fun' (hg.norm.intervalIntegrable (μ := volume) 0 te) ?_ ?_
  · exact (Measurable.ite (measurableSet_le hdc.norm.measurable measurable_const) hg.measurable
      measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      show ‖(if ‖d s‖ ≤ ρ then g s else 0)‖ ≤ ‖g s‖
      split_ifs <;> simp

lemma lgb_snd_hasDeriv {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} {Z : ℝ → Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => (Z s i).2) (ChaosF.newtonField ζ β (Z t) i).2 t := by
  have h2 : HasFDerivAt (Prod.snd : Pos × Pos → Pos) (ContinuousLinearMap.snd ℝ Pos Pos) (Z t i) :=
    hasFDerivAt_snd
  have h3 := h2.comp_hasDerivAt t ((hasDerivAt_pi.1 (hZ t)) i)
  convert h3 using 1 <;> first | rfl | simp

/-- Last exit from `2r`: a pair within `r` at time `u`, and outside `2r` at time `0`, has integrated
relative speed `≥ r` on `{‖d‖ ≤ 2r}` over `[0, te]`. -/
lemma lgb_cross {d w : ℝ → Pos} (hd : ∀ s, HasDerivAt d (w s) s) (hw : Continuous w)
    {te r u : ℝ} (hr : 0 < r) (hu : u ∈ Icc 0 te) (hdu : ‖d u‖ ≤ r) (hd0 : 2 * r < ‖d 0‖) :
    r ≤ ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) := by
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hu0 : 0 ≤ u := hu.1
  have hute : u ≤ te := hu.2
  set S : Set ℝ := {s | 2 * r ≤ ‖d s‖} ∩ Icc 0 u with hS
  have hSne : S.Nonempty := ⟨0, le_of_lt hd0, le_refl 0, hu0⟩
  have hSbdd : BddAbove S := ⟨u, fun s hs => hs.2.2⟩
  have hSc : IsClosed S := (isClosed_le continuous_const hdc.norm).inter isClosed_Icc
  have hσS : sSup S ∈ S := hSc.csSup_mem hSne hSbdd
  set σ := sSup S with hσdef
  have hσ2 : 2 * r ≤ ‖d σ‖ := hσS.1
  have hσ0 : 0 ≤ σ := hσS.2.1
  have hσu : σ ≤ u := hσS.2.2
  have hnot : ∀ s, σ < s → s ≤ u → ‖d s‖ < 2 * r := by
    intro s hs1 hs2
    by_contra h
    have hle : s ≤ σ := le_csSup hSbdd ⟨not_lt.1 h, ⟨by linarith, hs2⟩⟩
    linarith
  -- the integrand equals `‖w‖` on `(σ, u]`
  have hae : ∫ s in σ..u, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) = ∫ s in σ..u, ‖w s‖ := by
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun s hs => ?_
    rw [Set.uIoc_of_le hσu] at hs
    rw [if_pos (le_of_lt (hnot s hs.1 hs.2))]
  have hdiff : ∫ s in σ..u, w s = d u - d σ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hw.intervalIntegrable _ _)
  have hnorm : ‖d u - d σ‖ ≤ ∫ s in σ..u, ‖w s‖ := by
    rw [← hdiff]
    exact intervalIntegral.norm_integral_le_integral_norm hσu
  have hlow : r ≤ ‖d u - d σ‖ := by
    have h1 := norm_sub_norm_le (d σ) (d u)
    rw [norm_sub_rev] at h1
    linarith
  have hgint : IntegrableOn (fun s => if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) (Icc 0 te) := by
    have := lgb_ind_int hdc hw.norm (2 * r) te
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at this
    exact this
  have hmono : ∫ s in σ..u, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) ≤
      ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) := by
    refine intervalIntegral.integral_mono_interval hσ0 hσu hute ?_ (lgb_ind_int hdc hw.norm (2 * r) te)
    refine ae_of_all _ fun s => ?_
    show (0 : ℝ) ≤ (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0)
    split_ifs
    · exact norm_nonneg _
    · exact le_refl _
  rw [hae] at hmono
  linarith

/-- One ordered pair: `1{∃u ∈ [0,te], ‖d u‖ ≤ r} ≤ 1{‖d 0‖ ≤ 2r} + r⁻¹ ∫_0^te ‖w‖ 1{‖d‖ ≤ 2r}`. -/
lemma lgb_pair_le {d w : ℝ → Pos} (hd : ∀ s, HasDerivAt d (w s) s) (hw : Continuous w)
    {te r : ℝ} (hr : 0 < r) (hte : 0 ≤ te) :
    (if ∃ u ∈ Icc 0 te, ‖d u‖ ≤ r then (1 : ℝ) else 0) ≤
      (if ‖d 0‖ ≤ 2 * r then (1 : ℝ) else 0) +
        r⁻¹ * ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) := by
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) := by
    refine intervalIntegral.integral_nonneg hte fun s _ => ?_
    split_ifs
    · exact norm_nonneg _
    · exact le_refl _
  have hi0 : 0 ≤ (if ‖d 0‖ ≤ 2 * r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases hex : ∃ u ∈ Icc 0 te, ‖d u‖ ≤ r
  · rw [if_pos hex]
    obtain ⟨u, hu, hdu⟩ := hex
    by_cases h0 : ‖d 0‖ ≤ 2 * r
    · rw [if_pos h0]
      have : (0 : ℝ) ≤ r⁻¹ * ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) :=
        mul_nonneg (inv_nonneg.2 hr.le) hnn
      linarith
    · rw [if_neg h0]
      push_neg at h0
      have hc := lgb_cross hd hw hr hu hdu h0
      have : 1 ≤ r⁻¹ * ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hr]
        linarith
      linarith
  · rw [if_neg hex]
    have : (0 : ℝ) ≤ r⁻¹ * ∫ s in (0 : ℝ)..te, (if ‖d s‖ ≤ 2 * r then ‖w s‖ else 0) :=
      mul_nonneg (inv_nonneg.2 hr.le) hnn
    linarith

/-- The ordered-pair summand: the initial indicator at radius `2r` plus `r⁻¹` times the weighted time
integral of the pair indicator at radius `2r`. -/
noncomputable def lgbA {N : ℕ} (Z : ℝ → Config N) (r te : ℝ) (i j : Fin N) : ℝ :=
  (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * r then (1 : ℝ) else 0) +
    r⁻¹ * ∫ s in (0 : ℝ)..te, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s j).2‖) else 0)

lemma lgbA_nonneg {N : ℕ} {ζ : ℝ → ℝ} {β : ℝ} (Z : ℝ → Config N) (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t)
    {te r : ℝ} (hte : 0 ≤ te) (hr : 0 < r) (i j : Fin N) : 0 ≤ lgbA Z r te i j := by
  unfold lgbA
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..te, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s j).2‖) else 0) :=
    intervalIntegral.integral_nonneg hte fun s _ => by
      split_ifs
      · positivity
      · exact le_refl _
  have h2 : 0 ≤ (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact add_nonneg h2 (mul_nonneg (inv_nonneg.2 hr.le) h1)

lemma lgb_pair_bound {N : ℕ} {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) {te r : ℝ} (hte : 0 ≤ te) (hr : 0 < r)
    {i j : Fin N} :
    (if ∃ u ∈ Icc 0 te, ‖(Z u i).1 - (Z u j).1‖ ≤ r then (1 : ℝ) else 0) ≤
      lgbA Z r te i j + lgbA Z r te j i := by
  have hd : ∀ s, HasDerivAt (fun s => (Z s i).1 - (Z s j).1) ((Z s i).2 - (Z s j).2) s :=
    fun s => (lgb_fst_hasDeriv hZ i s).sub (lgb_fst_hasDeriv hZ j s)
  have hw : Continuous (fun s => (Z s i).2 - (Z s j).2) := (lgb_vel_cont hZ i).sub (lgb_vel_cont hZ j)
  have hP := lgb_pair_le hd hw hr hte
  have hsw : ∀ s, ‖(Z s j).1 - (Z s i).1‖ = ‖(Z s i).1 - (Z s j).1‖ := fun s => norm_sub_rev _ _
  have hdc : Continuous (fun s => (Z s i).1 - (Z s j).1) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hVi : Continuous (fun s => (Z s i).2) := lgb_vel_cont hZ i
  have hVj : Continuous (fun s => (Z s j).2) := lgb_vel_cont hZ j
  have hgi : Continuous (fun s => 1 + ‖(Z s i).2‖) := continuous_const.add hVi.norm
  have hgj : Continuous (fun s => 1 + ‖(Z s j).2‖) := continuous_const.add hVj.norm
  have hint1 := lgb_ind_int hdc hgj (2 * r) te
  have hint2 := lgb_ind_int hdc hgi (2 * r) te
  have hint3 := lgb_ind_int hdc hw.norm (2 * r) te
  have hmono : (∫ s in (0 : ℝ)..te, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then ‖(Z s i).2 - (Z s j).2‖ else 0)) ≤
      (∫ s in (0 : ℝ)..te, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s j).2‖) else 0)) +
        (∫ s in (0 : ℝ)..te, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s i).2‖) else 0)) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_mono_on hte hint3 (hint1.add hint2) fun s _ => ?_
    show (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then ‖(Z s i).2 - (Z s j).2‖ else 0) ≤
      (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s j).2‖) else 0) +
        (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * r then (1 + ‖(Z s i).2‖) else 0)
    split_ifs
    · have := norm_sub_le (Z s i).2 (Z s j).2
      linarith [norm_nonneg (Z s i).2, norm_nonneg (Z s j).2]
    · norm_num
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hr.le : (0 : ℝ) ≤ r⁻¹)
  rw [mul_add] at hmul
  have h0 : 0 ≤ (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  unfold lgbA
  simp only [hsw]
  linarith

lemma lgb_count {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) {N : ℕ} (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) {te r : ℝ} (hte : 0 ≤ te) (hr : 0 < r) :
    (trjPairCount Z 0 te r : ℝ) ≤ ∑ i, ∑ j ∈ univ.erase i, lgbA Z r te i j := by
  have hcount : (trjPairCount Z 0 te r : ℝ) ≤
      ∑ p : Fin N × Fin N, (if p.1 < p.2 then lgbA Z r te p.1 p.2 + lgbA Z r te p.2 p.1 else 0) := by
    unfold trjPairCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro p _
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt]
      by_cases hex : ∃ u ∈ Icc 0 te, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r
      · rw [if_pos ⟨hlt, hex⟩]
        have := lgb_pair_bound hζ Z hZ hte hr (i := p.1) (j := p.2)
        rw [if_pos hex] at this
        exact this
      · rw [if_neg (fun h => hex h.2)]
        exact add_nonneg (lgbA_nonneg Z hZ hte hr _ _) (lgbA_nonneg Z hZ hte hr _ _) |>.trans_eq' rfl
    · rw [if_neg hlt, if_neg (fun h => hlt h.1)]
  have hswap : ∑ p : Fin N × Fin N, (if p.1 < p.2 then lgbA Z r te p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, (if p.2 < p.1 then lgbA Z r te p.1 p.2 else 0) :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun p => rfl)
  have hpt : ∀ p : Fin N × Fin N, ((if p.1 < p.2 then lgbA Z r te p.1 p.2 else 0) +
      (if p.2 < p.1 then lgbA Z r te p.1 p.2 else 0)) = (if p.1 ≠ p.2 then lgbA Z r te p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos (ne_of_lt h), add_zero]
    · rw [if_neg (not_lt.2 h.le), if_neg (not_lt.2 h.ge), if_neg (not_not.2 h), add_zero]
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos (ne_of_gt h), zero_add]
  calc (trjPairCount Z 0 te r : ℝ)
      ≤ ∑ p : Fin N × Fin N, (if p.1 < p.2 then lgbA Z r te p.1 p.2 + lgbA Z r te p.2 p.1 else 0) := hcount
    _ = ∑ p : Fin N × Fin N, (if p.1 < p.2 then lgbA Z r te p.1 p.2 else 0) +
          ∑ p : Fin N × Fin N, (if p.1 < p.2 then lgbA Z r te p.2 p.1 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp
    _ = ∑ p : Fin N × Fin N, ((if p.1 < p.2 then lgbA Z r te p.1 p.2 else 0) +
          (if p.2 < p.1 then lgbA Z r te p.1 p.2 else 0)) := by
        rw [hswap, Finset.sum_add_distrib]
    _ = ∑ p : Fin N × Fin N, (if p.1 ≠ p.2 then lgbA Z r te p.1 p.2 else 0) :=
        Finset.sum_congr rfl fun p _ => hpt p
    _ = ∑ i, ∑ j ∈ univ.erase i, lgbA Z r te i j := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp [eq_comm]

end ChaosF.Proofs
