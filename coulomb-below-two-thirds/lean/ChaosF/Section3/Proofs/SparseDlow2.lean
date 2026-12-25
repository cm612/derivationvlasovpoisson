module

public import ChaosF.Section3.Proofs.SparseDlow

/-! # Part F, Section 3: integration of the cell covers (`sd_low`, second half)

Integrals over `[0, t_f]` of the indicator `1(t < T)` times a function are integrals over `[0, T]`
(`sd_ite_int`); integrability of the cell integrands `sdW`, `sdX` (`sd_W_int`, `sd_X_int`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The indicator of `t < T` of an interval-integrable function is interval-integrable. -/
lemma sd_ite_ii {g : ℝ → ℝ} {tf T : ℝ} (h0 : 0 ≤ tf) (hg : IntervalIntegrable g volume 0 tf) :
    IntervalIntegrable (fun t => if t < T then g t else 0) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0] at hg ⊢
  have := hg.indicator (measurableSet_Iio (a := T))
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioc
  simp only [Set.indicator_apply, Set.mem_Iio]

/-- `∫_0^{t_f} 1(t < T) g(t) dt = ∫_0^T g(t) dt` for `0 ≤ T ≤ t_f`. -/
lemma sd_ite_int {g : ℝ → ℝ} {tf T : ℝ} (h0 : 0 ≤ tf) (hT0 : 0 ≤ T) (hTf : T ≤ tf)
    (hg : IntervalIntegrable g volume 0 tf) :
    ∫ t in (0 : ℝ)..tf, (if t < T then g t else 0) = ∫ t in (0 : ℝ)..T, g t := by
  have hψ := sd_ite_ii (T := T) h0 hg
  have hgT : IntervalIntegrable g volume 0 T :=
    hg.mono_set (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
  have hψT : IntervalIntegrable (fun t => if t < T then g t else 0) volume 0 T :=
    hψ.mono_set (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
  have hψ2 : IntervalIntegrable (fun t => if t < T then g t else 0) volume T tf :=
    hψ.mono_set (by rw [Set.uIcc_of_le hTf, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc hT0 le_rfl)
  have hzero : ∫ t in T..tf, (if t < T then g t else 0) = 0 := by
    have hv : ∀ t ∈ uIcc T tf, (if t < T then g t else 0) = (fun _ => (0 : ℝ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hTf] at ht
      simp only
      rw [if_neg (not_lt.2 ht.1)]
    rw [intervalIntegral.integral_congr hv]
    simp
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ T := by
    rw [ae_iff]
    have e : {x : ℝ | ¬ x ≠ T} = {T} := by ext x; simp
    rw [e]; exact measure_singleton _
  have hfirst : ∫ t in (0 : ℝ)..T, (if t < T then g t else 0) = ∫ t in (0 : ℝ)..T, g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx hxI
    rw [Set.uIoc_of_le hT0] at hxI
    rw [if_pos (lt_of_le_of_ne hxI.2 hx)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hψT hψ2, hzero, add_zero, hfirst]

/-- Interval integrability of a cell sum of the form `∑_{i∈near} ∑_{j∈near, i<j} Y t i j`, from the
continuity of `Y` and the measurability of the membership sets. -/
lemma sd_near_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A 0 tf γ f) (H V : ℝ) (q : Phase) (h0 : 0 ≤ tf) (Y : ℝ → Fin N → Fin N → ℝ)
    (hY : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => Y t i j) (Icc 0 tf)) :
    IntervalIntegrable (fun t => ∑ i ∈ near A H 0 t (10 * V) q (γ t),
      ∑ j ∈ (near A H 0 t (10 * V) q (γ t)).filter (fun j => i < j), Y t i j) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
  have hI : IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ i ∈ near A H 0 t (10 * V) q (γ t) ∧ j ∈ near A H 0 t (10 * V) q (γ t) then Y t i j else 0))
      (Icc 0 tf) := by
    refine sci_ite2 A Y (fun t i j => i < j ∧ i ∈ near A H 0 t (10 * V) q (γ t) ∧
      j ∈ near A H 0 t (10 * V) q (γ t)) hY ?_
    intro i hi j hj
    exact sci_meas_and (i < j) (sci_meas hsys hi H 0 (10 * V) q) (sci_meas hsys hj H 0 (10 * V) q)
  refine hI.congr_fun (fun t _ => ?_) measurableSet_Icc
  exact sd_conv A (near A H 0 t (10 * V) q (γ t)) (Finset.filter_subset _ _) (Y t)

/-- The `W`-part of a cell (the pairs of its `10V`-neighbourhood with `|Δv|`) is integrable on `[0, t_f]`. -/
lemma sd_W_int {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {A : Finset (Fin N)} {tf : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A 0 tf γ f) (H V : ℝ) (q : Phase)
    (h0 : 0 ≤ tf) :
    IntervalIntegrable (fun t => ∑ i ∈ near A H 0 t (10 * V) q (γ t),
      ∑ j ∈ (near A H 0 t (10 * V) q (γ t)).filter (fun j => i < j),
        pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) volume 0 tf := by
  refine sd_near_int hsys H V q h0 (fun t i j => pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ?_
  intro i hi j hj
  exact (sci_pairF hζ hε hsys hi hj).mul (((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm)

/-- The `r/H`-part of a cell, `∑ F |Δx|/H`, is integrable on `[0, t_f]`. -/
lemma sd_X_int {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {A : Finset (Fin N)} {tf : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A 0 tf γ f) (H V : ℝ) (q : Phase)
    (h0 : 0 ≤ tf) (hH : 0 < H) :
    IntervalIntegrable (fun t => ∑ i ∈ near A H 0 t (10 * V) q (γ t),
      ∑ j ∈ (near A H 0 t (10 * V) q (γ t)).filter (fun j => i < j),
        pairF ζ ε (γ t) i j * (‖(γ t i).1 - (γ t j).1‖ / H)) volume 0 tf := by
  refine sd_near_int hsys H V q h0 (fun t i j => pairF ζ ε (γ t) i j * (‖(γ t i).1 - (γ t j).1‖ / H)) ?_
  intro i hi j hj
  exact (sci_pairF hζ hε hsys hi hj).mul ((((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm).div_const H)

end ChaosF.Proofs
