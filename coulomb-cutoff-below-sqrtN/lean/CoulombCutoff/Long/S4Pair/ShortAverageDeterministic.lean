module
public import CoulombCutoff.Long.S4Pair.ShortAverageTube
public import CoulombCutoff.Short.S4Average.Visits

/-!
# Deterministic encounter comparison for rev3 §4.7

Compare the shifted marks with the reference flow from the start of each time window.
At the stopping time, continue positions along the Vlasov flow; the velocities match
at the join. The anchored comparison retains the elapsed-time factor in the position
error. Graph degree bounds then control omitted labels, and the time-window estimate
turns the duration of a visit into a bound for one integrated shell contribution.
These are prerequisites for `int_R_small`, not the completed estimate.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal Classical

/-- Position comparison with the same starting position: a uniform velocity error `δ` costs
`δ⋅(s-a)`, rather than the absolute phase error at the two times. -/
theorem shortAvg_position_anchor {a b d : ℝ} {X Y U V : ℝ → Pos}
    (hX : ∀ s ∈ Icc a b, HasDerivWithinAt X (U s) (Icc a b) s)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (V s) (Icc a b) s)
    (hvel : ∀ s ∈ Icc a b, ‖U s - V s‖ ≤ d)
    (hanchor : X a = Y a) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖X s - Y s‖ ≤ d * (s-a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => X s - Y s) (f' := fun s => U s - V s)
    (fun s hs => (hX s hs).sub (hY s hs)) hvel (convex_Icc a b) ha hs
  simpa only [hanchor, sub_self, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] using hh

/-- A nearby orbit with a relaxed error persists inside an enlarged tube. The phase constraint
is the one dictated by the block-start sparse graph, not by the starting time of the inner
primitive. -/
theorem shortAvg_transfer_visit {X : ℝ → Phase → Pos} {J D r e : ℝ}
    {z z' : Phase} {R : ℝ → Pos} {s : ℝ}
    (hD : phaseDist z z' ≤ D) (hs : s ∈ Icc 0 J) (hr : ‖R s‖ ≤ r)
    (he : ‖X s z - X s z' - R s‖ ≤ e) :
    (z, z') ∈ shortAvgTubeRel X J D (r+e) := by
  refine ⟨hD, s, hs, ?_⟩
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hr he)

/-- Fubini bound for a moving-window visit count. The support set is an actual relative-position
tube on the expanded block, so its overlap with any translated outer interval costs at most
the total visit duration. This also applies after changing the length of the last outer interval. -/
theorem shortAvg_window_lintegral_le {E : Set ℝ} (hE : MeasurableSet E)
    {a b m : ℝ} (_hm : 0 ≤ m) :
    (∫⁻ t in Icc a b, ∫⁻ s in Icc (0 : ℝ) m,
      E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s)) ≤ ENNReal.ofReal m * volume E := by
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  have hF : Measurable (Function.uncurry (fun t s : ℝ => f (t+s))) :=
    hf.comp (measurable_fst.add measurable_snd)
  change (∫⁻ t in Icc a b, ∫⁻ s in Icc (0 : ℝ) m, f (t+s)) ≤ _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hdom (s : ℝ) : ∫⁻ t in Icc a b, f (t+s) ≤ volume E := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have hpres : MeasurePreserving (fun t : ℝ => t+s) volume volume :=
      measurePreserving_add_right volume s
    rw [hpres.lintegral_comp hf]
    simp [f, lintegral_indicator hE]
  refine (lintegral_mono hdom).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- Shell arithmetic for the inner weighted derivative terms of the short primitive. At
moderate velocity, the score difference cancels the inverse speed of the duration estimate;
the remaining terms are controlled by `m⋅M≤U` and `m²⋅M≤r`. -/
theorem shortAvg_shell_cost {N m r U M : ℝ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (hU : 0 < U) (hm1 : m ≤ 1) (hM : 0 ≤ M) (hMU : m*M ≤ U) (hMR : m^2*M ≤ r) :
    (U/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + U/r^3)) * m * (r/U)
      ≤ 4/(N*r) := by
  have h1 : m*M / U ≤ 1 := (div_le_one hU).mpr hMU
  have h2 : m^2*M / r ≤ 1 := (div_le_one hr).mpr hMR
  have h3 : m^2*M / U ≤ 1 := by
    refine (div_le_one hU).mpr ?_
    calc m^2*M = m*(m*M) := by ring
      _ ≤ m*M := mul_le_of_le_one_left (by positivity) hm1
      _ ≤ U := hMU
  have hE : (U/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + U/r^3)) * m * (r/U) =
      (1 + m*M/U + m^2*M/U + m^2*M/r)/(N*r) := by field_simp; ring
  rw [hE]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For an undirected sparse block graph, charging edges only when one endpoint is in the
current omitted set costs twice the cardinality of that set, uniformly as it changes in time.
This lemma counts directed pairs as in `Rlong`. -/
theorem shortAvg_graph_omitted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset ι) (K : ι → ι → ℝ) {D C : ℝ} (_hD : 0 ≤ D) (hC : 0 ≤ C)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, K i j ≤ D) (F : ι → ι → ℝ)
    (hF : ∀ i j, i ≠ j → F i j ≤ C * K i j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else F i j) ≤
      2 * C * D * (Gᶜ.card : ℝ) := by
  let k (i j : ι) : ℝ := if i = j then 0 else K i j
  have hkrow (i : ι) : ∑ j, k i j ≤ D := by
    have H := Finset.add_sum_erase (Finset.univ : Finset ι) (fun j => k i j) (Finset.mem_univ i)
    rw [show k i i = 0 by simp [k], zero_add] at H
    rw [← H]
    refine (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)).trans (hrow i)
    simp [k, (Finset.ne_of_mem_erase hj).symm]
  let q (i : ι) := if i ∈ G then (0 : ℝ) else 1
  have hq (i : ι) : 0 ≤ q i := by by_cases hi : i ∈ G <;> simp [q, hi]
  have hqsum : (∑ i, q i) = (Gᶜ.card : ℝ) := by
    rw [← Finset.sum_compl_add_sum G,
      Finset.sum_congr rfl (fun i hi => by simp [q, Finset.mem_compl.1 hi] : ∀ i ∈ Gᶜ, q i = 1),
      Finset.sum_congr rfl (fun i hi => by simp [q, hi] : ∀ i ∈ G, q i = 0),
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hstep (i j : ι) (hj : j ∈ Finset.univ.erase i) :
      (if i ∈ G ∧ j ∈ G then 0 else F i j) ≤ C * (q i * k i j + q j * k j i) := by
    have hne := (Finset.ne_of_mem_erase hj).symm
    by_cases hi : i ∈ G <;> by_cases hjG : j ∈ G
    · simp [q, hi, hjG]
    · simpa [q, k, hi, hjG, hne, hne.symm, ← hKs i j] using hF i j hne
    · simpa [q, k, hi, hjG, hne, hne.symm] using hF i j hne
    · rw [ite_eq_right (fun h => hi h.1)]
      refine (hF i j hne).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [show q i = 1 by simp [q, hi], show q j = 1 by simp [q, hjG], one_mul, one_mul]
      simp only [k, ite_eq_right hne, ite_eq_right hne.symm]
      exact le_add_of_nonneg_right (hK j i)
  have he (i : ι) :
      (∑ j ∈ Finset.univ.erase i, C * (q i * k i j + q j * k j i)) =
        ∑ j, C * (q i * k i j + q j * k j i) := by
    have H := Finset.add_sum_erase (Finset.univ : Finset ι) (fun j => C * (q i * k i j + q j * k j i))
      (Finset.mem_univ i)
    have hzero : k i i = 0 := by simp [k]
    simpa only [hzero, mul_zero, add_zero, zero_add] using H
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hstep i j hj).trans ?_
  simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hflip : (∑ i, ∑ j, q j * k j i) = ∑ i, ∑ j, q i * k i j := Finset.sum_comm
  rw [hflip]
  have hsum : (∑ i, ∑ j, q i * k i j) ≤ (Gᶜ.card : ℝ) * D := by
    simp_rw [← Finset.mul_sum]
    rw [← hqsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hkrow i) (hq i)
  have hh := mul_le_mul_of_nonneg_left (add_le_add hsum hsum) hC
  exact hh.trans_eq (by ring)

/-- Patch the position of an actual trajectory to the reference trajectory. Matching velocities
at the join means the patched positions remain differentiable at the stop time itself. -/
theorem shortAvg_position_paste {a : ℝ} {X Y U V : ℝ → Pos}
    (hX : ∀ s, HasDerivAt X (U s) s) (hY : ∀ s, HasDerivAt Y (V s) s)
    (hpos : X a = Y a) (hvel : U a = V a) (s : ℝ) :
    HasDerivAt (fun t => if t ≤ a then X t else Y t)
      (if s ≤ a then U s else V s) s := by
  rcases lt_trichotomy s a with h | rfl | h
  · rw [ite_eq_left h.le]
    refine (hX s).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    exact ite_eq_left (show t ≤ a from ht.le)
  · rw [ite_eq_left le_rfl]
    have h₁ : HasDerivWithinAt (fun t => if t ≤ s then X t else Y t) (U s) (Iic s) s :=
      (hX s).hasDerivWithinAt.congr_of_mem (fun t ht => ite_eq_left ht) le_rfl
    have h₂ : HasDerivWithinAt (fun t => if t ≤ s then X t else Y t) (U s) (Ici s) s := by
      rw [hvel]
      refine (hY s).hasDerivWithinAt.congr_of_mem (fun t ht => ?_) le_rfl
      rcases ht.eq_or_lt with rfl | hh
      · simpa using hpos
      · exact ite_eq_right hh.not_ge
    have hh := h₁.union h₂
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  · rw [ite_eq_right h.not_ge]
    refine (hY s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact ite_eq_right (show ¬ t ≤ a from ht.not_ge)

/-- Unlike accelerating through the stopping-time endpoint, this continuation preserves
continuity of the velocity and differentiability of the position. -/
noncomputable def shortAvgExtended {N : ℕ} (Φ : ℝ → Config N → Config N)
    (φ : ℝ → ℝ → Phase → Phase) (ts : ℝ) (Z₀ : Config N) (s : ℝ) (i : Fin N) : Phase :=
  if s ≤ ts then Φ s Z₀ i else φ s ts (Φ ts Z₀ i)

theorem shortAvgExtended_position_hasDerivAt {N : ℕ} {K : Pos → Pos} {ω : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsParticleFlow K Φ) (hφ : IsVlasovCharacteristic ω f φ)
    (ts : ℝ) (Z₀ : Config N) (i : Fin N) (s : ℝ) :
    HasDerivAt (fun t => (shortAvgExtended Φ φ ts Z₀ t i).1)
      (shortAvgExtended Φ φ ts Z₀ s i).2 s := by
  have hpart (t : ℝ) : HasDerivAt (fun s => (Φ s Z₀ i).1) (Φ t Z₀ i).2 t := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt
      |>.comp_hasDerivAt t (hΦ.deriv Z₀ t)
    exact hasFDerivAt_fst.comp_hasDerivAt t h
  have href (t : ℝ) : HasDerivAt (fun s => (φ s ts (Φ ts Z₀ i)).1)
      (φ t ts (Φ ts Z₀ i)).2 t :=
    HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos)
      t hasFDerivAt_fst (hφ.deriv _ _ t)
  have he := hφ.self ts (Φ ts Z₀ i)
  have H := shortAvg_position_paste hpart href (congrArg Prod.fst he).symm
    (congrArg Prod.snd he).symm s
  have h₁ : (fun t => (shortAvgExtended Φ φ ts Z₀ t i).1) =
      fun t => if t ≤ ts then (Φ t Z₀ i).1 else (φ t ts (Φ ts Z₀ i)).1 := by
    funext t
    unfold shortAvgExtended
    split_ifs <;> rfl
  have h₂ : (shortAvgExtended Φ φ ts Z₀ s i).2 =
      if s ≤ ts then (Φ s Z₀ i).2 else (φ s ts (Φ ts Z₀ i)).2 := by
    unfold shortAvgExtended
    split_ifs <;> rfl
  rw [h₁, h₂]
  exact H

/-- Stability of the continued paths past the stopping time, stated using a uniform Lipschitz
constant for the characteristics. No particle-path regularity beyond the stop is assumed. -/
theorem shortAvgExtended_close {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (hω : ω = 1 ∨ ω = -1) (ts : ℝ) (Z₀ : Config N) (i : Fin N)
    {s C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hclose : ∀ t ≤ ts, ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ ≤ δ)
    (hLip : ∀ z z', ‖φ s ts z - φ s ts z'‖ ≤ C * ‖z-z'‖) :
    ‖shortAvgExtended Φ φ ts Z₀ s i - φ s 0 (Z₀ i)‖ ≤ C * δ := by
  by_cases hs : s ≤ ts
  · rw [shortAvgExtended, ite_eq_left hs]
    exact (hclose s hs).trans (le_mul_of_one_le_left hδ hC)
  · rw [shortAvgExtended, ite_eq_right hs, ← IsVlasovCharacteristic.comp hω hf hφ s ts 0 (Z₀ i)]
    exact (hLip _ _).trans (mul_le_mul_of_nonneg_left (hclose ts le_rfl) (zero_le_one.trans hC))

/-- If an actual curve is close in phase space to a reference characteristic, a second
characteristic launched at its actual position (and with only a small velocity shift) is
position-close by the stronger elapsed-time bound, including on a continued terminal block. -/
theorem shortAvg_anchored_characteristic {f : ℝ → Phase → ℝ} {ω : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {X : ℝ → Phase} {a b C δ : ℝ} {z zref : Phase}
    (hC : 0 ≤ C) (hX : ∀ s ∈ Icc a b, HasDerivWithinAt (fun t => (X t).1) (X s).2 (Icc a b) s)
    (hLip : ∀ s ∈ Icc a b, ∀ z z', ‖φ s a z - φ s a z'‖ ≤ C * ‖z-z'‖)
    (hclose : ∀ s ∈ Icc a b, ‖X s - φ s 0 zref‖ ≤ δ)
    (hzx : z.1 = (X a).1) (hzd : ‖z-X a‖ ≤ δ) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(X s).1 - (φ s a z).1‖ ≤ ((1+2*C)*δ)*(s-a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hstart : ‖z - φ a 0 zref‖ ≤ 2*δ := by
    rw [show z - φ a 0 zref = (z - X a) + (X a - φ a 0 zref) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hzd (hclose a ha)).trans_eq (by ring))
  have hYa : (X a).1 = (φ a a z).1 := by rw [hφ.self]; exact hzx.symm
  have hY (t : ℝ) : HasDerivAt (fun t => (φ t a z).1) (φ t a z).2 t :=
    HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos)
      t hasFDerivAt_fst (hφ.deriv _ _ t)
  refine shortAvg_position_anchor hX (fun t _ => (hY t).hasDerivWithinAt) (fun t ht => ?_) hYa hs
  have h1 : ‖φ t a z - φ t 0 zref‖ ≤ C * (2 * δ) := by
    rw [← IsVlasovCharacteristic.comp hω hf hφ t a 0 zref]
    exact (hLip t ht _ _).trans (mul_le_mul_of_nonneg_left hstart hC)
  have h2 : ‖X t - φ t a z‖ ≤ (1+2*C)*δ := by
    rw [show X t - φ t a z = (X t - φ t 0 zref) + (φ t 0 zref - φ t a z) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (φ t 0 zref) (φ t a z)]
    linarith [hclose t ht]
  exact (norm_snd_le (X t - φ t a z)).trans h2

/-- For block encounters retain only edges with at least one endpoint in the start-good set.
A retained centre uses the full degree bound; an omitted centre uses only its retained
neighbours. -/
theorem shortAvg_graph_block_incident {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset ι) (K : ι → ι → ℝ) (D : ℝ)
    (hrow : ∀ i, ∑ j ∈ G.erase i, K i j ≤ D)
    (hfull : ∀ i ∈ G, ∑ j ∈ Finset.univ.erase i, K i j ≤ D) :
    ∀ i, (∑ j ∈ Finset.univ.erase i, if i ∈ G ∨ j ∈ G then K i j else 0) ≤ D := by
  intro i
  by_cases hi : i ∈ G
  · simpa only [hi, true_or, ite_true] using hfull i hi
  · simp only [hi, false_or, ← Finset.sum_filter]
    have hS : ((Finset.univ.erase i).filter (fun j => j ∈ G)) = G.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hS]
    exact hrow i

/-- On the expanded block, apply the projection bound and integrate the shell envelope
over both times. The linear factor `m` comes from Fubini, not from bounding a single
window and multiplying by the length of the block. The radius is `Cv*r`. -/
theorem shortAvg_shell_lintegral_le {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r)
    (hX : ∀ s, HasDerivAt X (V s) s) (hv : ∀ s ∈ Icc 0 J, ‖V s-u‖ ≤ ‖u‖/2) :
    let E := {s : ℝ | s ∈ Icc 0 J ∧ ‖X s‖ ≤ Cv*r}
    let K := ‖u‖/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + ‖u‖/r^3)
    ENNReal.ofReal K * (∫⁻ t in Icc a b, ∫⁻ s in Icc 0 m,
      E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s)) ≤ ENNReal.ofReal (32*Cv/(N*r)) := by
  intro E K
  have hc : Continuous X := continuous_iff_continuousAt.2 (fun t => (hX t).continuousAt)
  have he : MeasurableSet E := measurableSet_Icc.inter (isClosed_le hc.norm continuous_const).measurableSet
  have hp : volume E ≤ ENNReal.ofReal (8*Cv*r/‖u‖) := by
    by_cases h : E.Nonempty
    · obtain ⟨s, hs⟩ := h
      exact visit_duration X V u J Cv r hJ hCv hr hu hX hv s hs.1 hs.2
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
      exact bot_le
  have hx : ENNReal.ofReal m * volume E ≤ ENNReal.ofReal m * ENNReal.ofReal (8*Cv*r/‖u‖) := by gcongr
  have hh := (shortAvg_window_lintegral_le (a := a) (b := b) he hm.le).trans hx
  have hh' : ENNReal.ofReal K * (∫⁻ t in Icc a b, ∫⁻ s in Icc 0 m,
      E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s)) ≤
      ENNReal.ofReal K * (ENNReal.ofReal m * ENNReal.ofReal (8*Cv*r/‖u‖)) := by gcongr
  refine hh'.trans ?_
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (shortAvg_shell_cost hN hm hr hu hm1 hM hMU hMR)
    (show 0 ≤ 8*Cv by positivity)
  have H : 8*Cv * (4/(N*r)) = 32*Cv/(N*r) := by ring
  rw [← H]
  convert h using 1
  dsimp only [K]
  ring

/-- Comparing to a differentiable reference velocity controls the variation of the actual
relative velocity without any bound on the actual acceleration. Only the reference
acceleration is used. -/
theorem shortAvg_velocity_variation {a b d A : ℝ} {V VR acc : ℝ → Pos}
    (hVR : ∀ s ∈ Icc a b, HasDerivWithinAt VR (acc s) (Icc a b) s)
    (hA : 0 ≤ A) (ha : ∀ s ∈ Icc a b, ‖acc s‖ ≤ A)
    (hv : ∀ s ∈ Icc a b, ‖V s - VR s‖ ≤ d)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖V s - V t‖ ≤ 2*d + A*(b-a) := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hVR ha (convex_Icc a b) ht hs
  have hst : ‖s-t‖ ≤ b-a := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hr : ‖VR s - VR t‖ ≤ A*(b-a) := hh.trans (mul_le_mul_of_nonneg_left hst hA)
  rw [show V s - V t = (V s - VR s) + (VR s - VR t) + (VR t - V t) by abel]
  refine norm_add₃_le.trans ?_
  rw [norm_sub_rev (VR t) (V t)]
  linarith [hv s hs, hv t ht]

end CoulombCutoff
