module

public import ChaosF.Section2.Proofs.ExtRow
public import ChaosF.Section2.LikelihoodDefs
public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: instantaneous exterior row (nodes F-I, file ExtInst)

Helper prefix `xt_`.  The frozen `outRow` equals the centred row sum `xt_cen` plus a bias that is
the same for every source `k`, so the bias of a row is at most `N` times the mean-field error. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Slices of a jointly measurable function are measurable (generic, to avoid unfolding). -/
lemma xt_slice_meas {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (Y : α → β → γ) (h : Measurable (fun p : α × β => Y p.1 p.2)) (x : α) :
    Measurable (Y x) :=
  h.comp (measurable_const.prodMk measurable_id)

/-- E1a: the frozen row minus its centred sum has norm at most `C_mean (d + 1/N)`. -/
lemma xt_row_bias {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) :
    ‖outRow (outForce χ ζ ε d) f t Z S i -
        ∑ k ∈ S.erase i, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
        (d + (N : ℝ)⁻¹) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hc : charge N = (N : ℝ)⁻¹ := rfl
  have hgm : Measurable (fun v : Pos => charge N • outForce χ ζ ε d v) :=
    (measurable_const_smul (charge N)).comp (xt_out_meas hχ hζ hε d)
  have hgB : ∀ v : Pos, ‖charge N • outForce χ ζ ε d v‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) := by
    intro v
    rw [norm_smul, hc, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd v).2 (inv_nonneg.mpr hNpos.le)
  -- the marginal identity for the charge-weighted kernel
  have hM : ∀ x : Pos, (∫ w : Phase, charge N • outForce χ ζ ε d (x - w.1)
        ∂RepulsiveChaos.markLaw f t) =
      charge N • ∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y) := by
    intro x
    refine (xt_marg_vec hf ht x hgm hgB).trans ?_
    have hfun : (fun y : Pos => CoulombCutoff.spatialDensity f t y •
        (charge N • outForce χ ζ ε d (x - y))) =
        fun y => charge N • (CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) :=
      funext fun y => smul_comm _ _ _
    rw [hfun, integral_smul]
  -- row minus centred sum is the constant bias times the number of sources
  have key : outRow (outForce χ ζ ε d) f t Z S i -
      ∑ k ∈ S.erase i, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k) =
      ∑ _k ∈ S.erase i, (charge N • (∫ y : Pos, CoulombCutoff.spatialDensity f t y •
        outForce χ ζ ε d ((Z i).1 - y)) - ((N : ℝ) - 1)⁻¹ • E f t (Z i).1) := by
    unfold outRow xt_cen
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hM]
    abel
  rw [key, Finset.sum_const, hc]
  have hB := xt_mean_field hχ hζ hf ht hε hεd hd N hN (Z i).1
  have hCnn : 0 ≤ 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf := by
    have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf :=
      RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
    have hBv : 0 ≤ RepulsiveChaos.ballVol := by
      unfold RepulsiveChaos.ballVol
      exact measureReal_nonneg
    have hCf : 0 ≤ Cf := hf.C_pos.le
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBv) hrb) (mul_nonneg (by norm_num) hCf)
  have hcard : ((S.erase i).card : ℝ) ≤ N := by
    have h1 : (S.erase i).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hdN : 0 ≤ d + (N : ℝ)⁻¹ := add_nonneg hd.le (inv_nonneg.mpr hNpos.le)
  refine (norm_nsmul_le).trans ?_
  refine (mul_le_mul hcard hB (norm_nonneg _) hNpos.le).trans
    (le_of_eq ?_)
  field_simp

/-- The variance constant `K` of the centred kernel (as in `xt_cen_var`). -/
noncomputable def xt_K (Cf cf : ℝ) : ℝ :=
  24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
    2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2

/-- The constant `C1` of the mass bound (as in `xt_abs_mass`). -/
noncomputable def xt_C1 (Cf cf : ℝ) : ℝ :=
  RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1

/-- The row constant of E1; it depends on the data and `a, L` but not on `N`. -/
noncomputable def xt_rowC (Cf cf a L : ℝ) : ℝ :=
  Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) + 2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) +
    2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf)

/-- E1: the instantaneous row is bounded by `C (p q/d²)` on an event of mass `exp(-a p)`. -/
theorem xt_row_final {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hp1 : 1 ≤ likelihoodScale N) (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ L * likelihoodScale N) (S : Finset (Fin N)) :
    ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
      ‖outRow (outForce χ ζ ε d) f t Z S i‖ ≤
        xt_rowC Cf cf a L * (likelihoodScale N * charge N / d ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  set μ := RepulsiveChaos.markLaw f t with hμ
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : charge (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := rfl
  have hqpos : 0 < charge (n + 1) := by rw [hq]; exact inv_pos.mpr hNpos
  have hNq : ((n + 1 : ℕ) : ℝ) * charge (n + 1) = 1 := by
    rw [hq]; exact mul_inv_cancel₀ hNpos.ne'
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hC1nn : 0 ≤ xt_C1 Cf cf := by
    unfold xt_C1
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
    linarith
  have hKnn : 0 ≤ xt_K Cf cf := by
    unfold xt_K
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hrb) hBv
    have h2 : 0 ≤ (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2 :=
      sq_nonneg _
    linarith
  have hCmean : 0 ≤ 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBv) hrb) (mul_nonneg (by norm_num) hCf)
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hpos_p : 0 < likelihoodScale (n + 1) := by linarith
  set p := likelihoodScale (n + 1) with hp
  set q := charge (n + 1) with hqdef
  set τ : ℝ := a * p + Real.log (6 * ((n + 1 : ℕ) : ℝ)) with hτ
  have hN2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (6 * ((n + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hτ0 : 0 ≤ τ := by
    have := mul_nonneg ha hpos_p.le
    linarith
  have hb : 0 < (32 + xt_C1 Cf cf) * q / d ^ 2 :=
    div_pos (mul_pos (by linarith) hqpos) (pow_pos hd 2)
  have hV : 0 ≤ xt_K Cf cf * q ^ 2 / d := div_nonneg (mul_nonneg hKnn (sq_nonneg q)) hd.le
  have hYb : ∀ x z, ‖xt_cen χ ζ ε d q μ x z‖ ≤ (32 + xt_C1 Cf cf) * q / d ^ 2 := by
    intro x z
    refine (xt_cen_bound hχ hζ hε hd hqpos.le μ x z).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg d)
    have := mul_le_mul_of_nonneg_right (show (32 : ℝ) ≤ 32 + xt_C1 Cf cf by linarith) hqpos.le
    linarith
  have hYv : ∀ x, ∫ z, ‖xt_cen χ ζ ε d q μ x z‖ ^ 2 ∂μ ≤ xt_K Cf cf * q ^ 2 / d := by
    intro x
    have h := xt_cen_var hf ht hχ hζ hε hd hd1 hqpos.le x
    unfold xt_K
    exact h
  have hYi : ∀ x, Integrable (xt_cen χ ζ ε d q μ x) μ := by
    intro x
    unfold xt_cen
    exact (xt_int_vec hχ hζ hε hd μ x).sub (integrable_const _)
  obtain ⟨G, hGm, hGmeas, hGgood⟩ := xt_row_generic (n := n) μ (xt_cen χ ζ ε d q μ)
    (xt_cen_joint (q := q) hχ hζ hε μ) (fun x => xt_cen_meas hχ hζ hε μ x) hYi
    (fun x => xt_cen_integral hχ hζ hε hd μ x) hb hV hYb hYv hτ0 S
  -- exceptional mass: N · 6 exp(-τ) = exp(-a p)
  have hmass : ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-τ)) =
      ENNReal.ofReal (1 * Real.exp (-a * p)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hτ, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      neg_mul, one_mul, Real.exp_neg]
    field_simp
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · show Measure.pi (fun _ : Fin (n + 1) => μ) Gᶜ ≤ _
    exact hGmeas.trans (le_of_eq hmass)
  · intro Z hZ i
    have hsrc := hGgood Z hZ i
    rw [Finset.filter_ne'] at hsrc
    have hbias := xt_row_bias hf ht hχ hζ hε hεd hd (N := n + 1) (by omega) Z S i
    rw [← hqdef, ← hμ, ← hq] at hbias
    have hT : τ ≤ (a + L) * p := by
      have := hlogN
      rw [hτ]
      nlinarith
    have hthr := xt_thr_le_real (n := n) (N := n + 1) (by push_cast; linarith)
      (K := xt_K Cf cf) (C1 := xt_C1 Cf cf) (T₁ := a + L) (p := p) (q := q) (d := d) (T := τ)
      hKnn hC1nn (by linarith) hpos_p.le hqpos.le hNq hd hdpq hτ0 hT
    have hd2' : d ^ 2 ≤ 1 := hd2
    have hdX : d ≤ p * q / d ^ 2 := by
      rw [le_div_iff₀ (pow_pos hd 2)]
      nlinarith [hdpq]
    have hqX : q ≤ p * q / d ^ 2 := by
      rw [le_div_iff₀ (pow_pos hd 2)]
      nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr hd2'), mul_nonneg hqpos.le (sub_nonneg.mpr hp1)]
    have hC2 : (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) * (d + q) ≤
        2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
          (p * q / d ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hdX hqX) hCmean]
    have htri : ‖outRow (outForce χ ζ ε d) f t Z S i‖ ≤
        ‖outRow (outForce χ ζ ε d) f t Z S i -
          ∑ k ∈ S.erase i, xt_cen χ ζ ε d q μ (Z i).1 (Z k)‖ +
        ‖∑ k ∈ S.erase i, xt_cen χ ζ ε d q μ (Z i).1 (Z k)‖ := by
      have := norm_add_le (outRow (outForce χ ζ ε d) f t Z S i -
          ∑ k ∈ S.erase i, xt_cen χ ζ ε d q μ (Z i).1 (Z k))
        (∑ k ∈ S.erase i, xt_cen χ ζ ε d q μ (Z i).1 (Z k))
      rwa [sub_add_cancel] at this
    have hfin : xt_rowC Cf cf a L * (p * q / d ^ 2) =
        Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) +
          2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) * (p * q / d ^ 2) +
        2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
          (p * q / d ^ 2) := by
      unfold xt_rowC
      ring
    linarith [htri, hbias, hsrc.le, hthr, hfin, hC2]

/-- The absolute-row constant of E2. -/
noncomputable def xt_absC (Cf cf a L : ℝ) : ℝ :=
  Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) + 2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) +
    xt_C1 Cf cf


/-- E2a: the Bernstein event for the absolute-row kernel `xt_abs` on mass `exp(-a p)`. -/
theorem xt_abs_event {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hp1 : 1 ≤ likelihoodScale N) (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ L * likelihoodScale N) (S : Finset (Fin N)) :
    ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
      ‖∑ k ∈ S.erase i, xt_abs χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) xt_unit
          (Z i).1 (Z k)‖ ≤
        Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) +
          2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) * (likelihoodScale N * charge N / d ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  set μ := RepulsiveChaos.markLaw f t with hμ
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : charge (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := rfl
  have hqpos : 0 < charge (n + 1) := by rw [hq]; exact inv_pos.mpr hNpos
  have hNq : ((n + 1 : ℕ) : ℝ) * charge (n + 1) = 1 := by
    rw [hq]; exact mul_inv_cancel₀ hNpos.ne'
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hC1nn : 0 ≤ xt_C1 Cf cf := by
    unfold xt_C1
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
    linarith
  have hKnn : 0 ≤ xt_K Cf cf := by
    unfold xt_K
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hrb) hBv
    have h2 : 0 ≤ (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2 :=
      sq_nonneg _
    linarith
  have hpos_p : 0 < likelihoodScale (n + 1) := by linarith
  set p := likelihoodScale (n + 1) with hp
  set q := charge (n + 1) with hqdef
  set τ : ℝ := a * p + Real.log (6 * ((n + 1 : ℕ) : ℝ)) with hτ
  have hN2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (6 * ((n + 1 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have hτ0 : 0 ≤ τ := by
    have := mul_nonneg ha hpos_p.le
    linarith
  have hb : 0 < (32 + xt_C1 Cf cf) * q / d ^ 2 :=
    div_pos (mul_pos (by linarith) hqpos) (pow_pos hd 2)
  have hV : 0 ≤ xt_K Cf cf * q ^ 2 / d := div_nonneg (mul_nonneg hKnn (sq_nonneg q)) hd.le
  have hYb : ∀ x z, ‖xt_abs χ ζ ε d q μ xt_unit x z‖ ≤ (32 + xt_C1 Cf cf) * q / d ^ 2 := by
    intro x z
    refine (xt_abs_bound hf ht hχ hζ hε hd hd1 hqpos.le x z).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg d)
    have := mul_le_mul_of_nonneg_right (show (16 : ℝ) + xt_C1 Cf cf ≤ 32 + xt_C1 Cf cf by linarith)
      hqpos.le
    unfold xt_C1 at this ⊢
    linarith
  have hYv : ∀ x, ∫ z, ‖xt_abs χ ζ ε d q μ xt_unit x z‖ ^ 2 ∂μ ≤ xt_K Cf cf * q ^ 2 / d := by
    intro x
    have h := xt_abs_var hf ht hχ hζ hε hd hd1 hqpos.le x
    unfold xt_K
    exact h
  have hYm : ∀ x, Measurable (xt_abs χ ζ ε d q μ xt_unit x) := fun x =>
    xt_slice_meas (xt_abs χ ζ ε d q μ xt_unit) (xt_abs_joint (d := d) (q := q) hχ hζ hε μ xt_unit) x
  obtain ⟨G, hGm, hGmeas, hGgood⟩ := xt_row_generic (n := n) μ (xt_abs χ ζ ε d q μ xt_unit)
    (xt_abs_joint (d := d) (q := q) hχ hζ hε μ xt_unit) hYm (fun x => xt_abs_int (q := q) hχ hζ hε hd μ x)
    (fun x => xt_abs_centred (q := q) hχ hζ hε hd μ x) hb hV hYb hYv hτ0 S
  have hmass : ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-τ)) =
      ENNReal.ofReal (1 * Real.exp (-a * p)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hτ, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      neg_mul, one_mul, Real.exp_neg]
    field_simp
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · show Measure.pi (fun _ : Fin (n + 1) => μ) Gᶜ ≤ _
    exact hGmeas.trans (le_of_eq hmass)
  · intro Z hZ i
    have hsrc := hGgood Z hZ i
    rw [Finset.filter_ne'] at hsrc
    have hT : τ ≤ (a + L) * p := by
      have hsplit' : (a + L) * p = a * p + L * p := by ring
      rw [hτ, hsplit']
      linarith
    have hthr := xt_thr_le_real (n := n) (N := n + 1) (by push_cast; linarith)
      (K := xt_K Cf cf) (C1 := xt_C1 Cf cf) (T₁ := a + L) (p := p) (q := q) (d := d) (T := τ)
      hKnn hC1nn (by linarith) hpos_p.le hqpos.le hNq hd hdpq hτ0 hT
    linarith [hsrc.le, hthr]

/-- E2: the absolute row `∑_k q ‖outForce(x_i - x_k)‖` is bounded by `xt_absC` on an event of
mass `exp(-a p)`, provided `p q/d² ≤ 1`. -/
theorem xt_abs_final {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hp1 : 1 ≤ likelihoodScale N) (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hX1 : likelihoodScale N * charge N / d ^ 2 ≤ 1)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ L * likelihoodScale N) (S : Finset (Fin N)) :
    ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
      ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ ≤ xt_absC Cf cf a L := by
  obtain ⟨G, hG, hgood⟩ := xt_abs_event hf ht hχ hζ hε hd hd1 hN ha hL hp1 hdpq hlogN S
  refine ⟨G, hG, fun Z hZ i => ?_⟩
  have hsrc := hgood Z hZ i
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNq : (N : ℝ) * charge N = 1 := by
    show (N : ℝ) * (N : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ hNpos.ne'
  have hqpos : 0 < charge N := by
    show 0 < (N : ℝ)⁻¹
    exact inv_pos.mpr hNpos
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hC1nn : 0 ≤ xt_C1 Cf cf := by
    unfold xt_C1
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
    linarith
  have hnn : 0 ≤ Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) +
      2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    have h1 : 0 ≤ 2 / 3 * (32 + xt_C1 Cf cf) * (a + L) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith [Real.sqrt_nonneg (2 * xt_K Cf cf * (a + L))]
  have hthrC := (mul_le_of_le_one_right hnn hX1)
  have hsrc' : ‖∑ k ∈ S.erase i, xt_abs χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) xt_unit
      (Z i).1 (Z k)‖ ≤ Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) +
        2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) := hsrc.trans hthrC
  have hsum_eq : ∑ k ∈ S.erase i, xt_abs χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t)
      xt_unit (Z i).1 (Z k) = (∑ k ∈ S.erase i, (charge N * ‖outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ -
        ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
          ∂(RepulsiveChaos.markLaw f t))) • xt_unit := by
    unfold xt_abs
    rw [Finset.sum_smul]
  have hnormeq : |∑ k ∈ S.erase i, (charge N * ‖outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ -
        ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
          ∂(RepulsiveChaos.markLaw f t))| =
      ‖∑ k ∈ S.erase i, xt_abs χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) xt_unit
        (Z i).1 (Z k)‖ := by
    rw [hsum_eq, norm_smul, xt_unit_norm, mul_one, Real.norm_eq_abs]
  have hscal := (abs_le.mp (hnormeq ▸ hsrc')).2
  have hM0 : 0 ≤ ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
      ∂(RepulsiveChaos.markLaw f t) :=
    integral_nonneg fun w => mul_nonneg hqpos.le (norm_nonneg _)
  have hM1 : ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
      ∂(RepulsiveChaos.markLaw f t) ≤ charge N * xt_C1 Cf cf := by
    have h2 : ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
        ∂(RepulsiveChaos.markLaw f t) = charge N *
          ∫ w : Phase, ‖outForce χ ζ ε d ((Z i).1 - w.1)‖ ∂(RepulsiveChaos.markLaw f t) :=
      integral_const_mul _ _
    rw [h2]
    exact mul_le_mul_of_nonneg_left (xt_abs_mass hf ht hχ hζ hε hd (Z i).1) hqpos.le
  have hcard : ((S.erase i).card : ℝ) ≤ N := by
    have h1 : (S.erase i).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hsplit : ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ =
      ∑ k ∈ S.erase i, (charge N * ‖outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ -
        ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
          ∂(RepulsiveChaos.markLaw f t)) +
      ((S.erase i).card : ℝ) * ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
        ∂(RepulsiveChaos.markLaw f t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcardM : ((S.erase i).card : ℝ) * ∫ w : Phase, charge N * ‖outForce χ ζ ε d ((Z i).1 - w.1)‖
      ∂(RepulsiveChaos.markLaw f t) ≤ (N : ℝ) * (charge N * xt_C1 Cf cf) :=
    mul_le_mul hcard hM1 hM0 hNpos.le
  have hNqC : (N : ℝ) * (charge N * xt_C1 Cf cf) = xt_C1 Cf cf := by
    rw [← mul_assoc, hNq, one_mul]
  rw [hsplit]
  unfold xt_absC
  linarith [hscal, hcardM, hNqC]

end ChaosF.Proofs
