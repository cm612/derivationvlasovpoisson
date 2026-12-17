module

public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.Bounds
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Occupation times of close encounters (rev4 R4.1.2, A.S1.5)

Tools for `q_r_asymp`: for the Vlasov characteristics `φ` of a classical solution with a short
datum, the probability `q_r(z)` that a partner drawn from `f_in` comes within `r` of the
particle started at `z` during `[0, T]` is `≍ r²`.

Both bounds go through the occupation time `∫₀ᵀ 1{|x_t(z') - x_t(z)| ≤ ρ} dt`:
* a visiting partner stays within `2r` for a time `≳ r / (|v'| + C)` (relative speed bounded);
* a partner with large relative velocity stays within `r` for a time `≲ r / |v' - v|` (the
  relative velocity changes by at most `2 C T` along the motion);
and Tonelli plus transport of `f_in` along the flow turn these into `r³ / r` bounds. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- A curve moving with speed `≤ L` and within `r` of the origin at `t₀ ∈ [0, T]` spends time
`≥ min (r / L) (T / 2)` within `2r` of the origin during `[0, T]`. -/
theorem occupation_ge {y w : ℝ → Pos} {T L r t₀ : ℝ} (hT : 0 < T) (hL : 0 < L) (hr : 0 ≤ r)
    (hy : ∀ t, HasDerivAt y (w t) t) (hw : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ L) (ht₀ : t₀ ∈ Icc 0 T)
    (hy₀ : ‖y t₀‖ ≤ r) :
    ENNReal.ofReal (min (r / L) (T / 2)) ≤ volume {t | t ∈ Icc 0 T ∧ ‖y t‖ ≤ 2 * r} := by
  set h := min (r / L) (T / 2) with hh
  have hh0 : 0 ≤ h := le_min (div_nonneg hr hL.le) (by linarith)
  have hclose : ∀ t ∈ Icc 0 T, |t - t₀| ≤ h → ‖y t‖ ≤ 2 * r := by
    intro t ht hd
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := y) (f' := w)
      (s := Icc 0 T) (x := t₀) (y := t) (C := L) (fun s _ => (hy s).hasDerivWithinAt) hw
      (convex_Icc _ _) ht₀ ht
    rw [Real.norm_eq_abs] at hmv
    have h1 : L * |t - t₀| ≤ r := by
      calc L * |t - t₀| ≤ L * (r / L) := by gcongr; exact hd.trans (min_le_left _ _)
        _ = r := by field_simp
    calc ‖y t‖ ≤ ‖y t - y t₀‖ + ‖y t₀‖ := norm_le_norm_sub_add _ _
      _ ≤ 2 * r := by linarith
  have hhT : h ≤ T / 2 := min_le_right _ _
  rcases le_total t₀ (T / 2) with hle | hle
  · calc ENNReal.ofReal h = volume (Icc t₀ (t₀ + h)) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ _ := by
        refine measure_mono fun t ht => ?_
        have htI : t ∈ Icc 0 T := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2]⟩
        exact ⟨htI, hclose t htI (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])⟩
  · calc ENNReal.ofReal h = volume (Icc (t₀ - h) t₀) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ _ := by
        refine measure_mono fun t ht => ?_
        have htI : t ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2, ht₀.2]⟩
        exact ⟨htI, hclose t htI (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])⟩

/-- A curve whose velocity stays within `|w 0| / 2` of `w 0 ≠ 0` spends time `≤ 8 r / |w 0|`
within `r` of the origin during `[0, T]` (its projection on `w 0` has speed `≥ |w 0| / 2`). -/
theorem occupation_le {y w : ℝ → Pos} {T r : ℝ}
    (hy : ∀ t, HasDerivAt y (w t) t) (hw : ∀ t ∈ Icc 0 T, ‖w t - w 0‖ ≤ ‖w 0‖ / 2)
    (hw0 : w 0 ≠ 0) :
    volume {t | t ∈ Icc 0 T ∧ ‖y t‖ ≤ r} ≤ ENNReal.ofReal (8 * r / ‖w 0‖) := by
  set S := {t | t ∈ Icc 0 T ∧ ‖y t‖ ≤ r}
  set a := ‖w 0‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hw0
  rcases S.eq_empty_or_nonempty with hS | ⟨t₁, ht₁⟩
  · rw [hS, measure_empty]; exact bot_le
  set g : ℝ → ℝ := fun t => inner ℝ (w 0) (y t) with hg
  have hgd : ∀ t, HasDerivAt g (inner ℝ (w 0) (w t)) t := fun t =>
    (innerSL ℝ (w 0)).hasFDerivAt.comp_hasDerivAt t (hy t)
  have hgd_ge : ∀ t ∈ Icc 0 T, a ^ 2 / 2 ≤ inner ℝ (w 0) (w t) := by
    intro t ht
    have h1 : inner ℝ (w 0) (w t) = a ^ 2 + inner ℝ (w 0) (w t - w 0) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h2 : |inner ℝ (w 0) (w t - w 0)| ≤ a * (a / 2) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact hw t ht)
    rw [h1]; nlinarith [abs_le.1 h2]
  have hmono : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → a ^ 2 / 2 * (t - s) ≤ g t - g s := by
    intro s hs t ht hst
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 T)
      (fun u _ => (hgd u).continuousAt.continuousWithinAt)
      (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) s hs t ht hst
    rw [(hgd u).deriv]
    exact hgd_ge u (interior_subset hu)
  have hgS : ∀ t ∈ S, |g t| ≤ a * r := fun t ht =>
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact ht.2)
  have hsub : S ⊆ Icc (t₁ - 4 * r / a) (t₁ + 4 * r / a) := by
    intro t ht
    have key : a ^ 2 / 2 * |t - t₁| ≤ 2 * (a * r) := by
      rcases le_total t₁ t with h | h
      · have := hmono t₁ ht₁.1 t ht.1 h
        rw [abs_of_nonneg (by linarith)]
        linarith [abs_le.1 (hgS t ht), abs_le.1 (hgS t₁ ht₁)]
      · have := hmono t ht.1 t₁ ht₁.1 h
        rw [abs_of_nonpos (by linarith)]
        linarith [abs_le.1 (hgS t ht), abs_le.1 (hgS t₁ ht₁)]
    have key' : |t - t₁| ≤ 4 * r / a := by
      rw [le_div_iff₀ ha0]; nlinarith
    rw [abs_le] at key'
    exact ⟨by linarith [key'.1], by linarith [key'.2]⟩
  calc volume S ≤ volume (Icc (t₁ - 4 * r / a) (t₁ + 4 * r / a)) := measure_mono hsub
    _ = ENNReal.ofReal (8 * r / a) := by rw [Real.volume_Icc]; congr 1; ring

section Kinematics

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}

/-- Velocity increments along a characteristic: `|v_t - v_s| ≤ C |t - s|` when `|E| ≤ C`. -/
theorem char_snd_sub_le (hφ : IsVlasovCharacteristic ω f φ) {a b C : ℝ}
    (hE : ∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ C) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (u : ℝ) (z : Phase) :
    ‖(φ t u z).2 - (φ s u z).2‖ ≤ C * |t - s| := by
  have hd : ∀ r, HasDerivAt (fun r => (φ r u z).2) (selfField ω f r (φ r u z).1) r := by
    intro r
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := φ r u z)).comp_hasDerivAt r (hφ.deriv u z r)
    exact this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => (φ r u z).2) (f' := fun r => selfField ω f r (φ r u z).1)
    (s := Icc a b) (x := s) (y := t) (C := C)
    (fun r _ => (hd r).hasDerivWithinAt) (fun r hr => hE r hr _) (convex_Icc _ _) hs ht
  simpa [Real.norm_eq_abs] using this

/-- Position increments along a characteristic: `|x_t - x_s| ≤ V |t - s|` when `|v| ≤ V`. -/
theorem char_fst_sub_le (hφ : IsVlasovCharacteristic ω f φ) {a b V : ℝ} (u : ℝ) (z : Phase)
    (hV : ∀ τ ∈ Icc a b, ‖(φ τ u z).2‖ ≤ V) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖(φ t u z).1 - (φ s u z).1‖ ≤ V * |t - s| := by
  have hd : ∀ r, HasDerivAt (fun r => (φ r u z).1) (φ r u z).2 r := by
    intro r
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ r u z)).comp_hasDerivAt r (hφ.deriv u z r)
    exact this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => (φ r u z).1) (f' := fun r => (φ r u z).2)
    (s := Icc a b) (x := s) (y := t) (C := V)
    (fun r _ => (hd r).hasDerivWithinAt) hV (convex_Icc _ _) hs ht
  simpa [Real.norm_eq_abs] using this

/-- The relative position of two characteristics started at time `0` has the relative velocity
as derivative. -/
theorem char_rel_hasDerivAt (hφ : IsVlasovCharacteristic ω f φ) (z z' : Phase) (t : ℝ) :
    HasDerivAt (fun r => (φ r 0 z').1 - (φ r 0 z).1) ((φ t 0 z').2 - (φ t 0 z).2) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ t 0 z')).comp_hasDerivAt t (hφ.deriv 0 z' t)
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ t 0 z)).comp_hasDerivAt t (hφ.deriv 0 z t)
  exact h1.sub h2

/-- Speed bound on `[0, T]` from the initial speed and `|E| ≤ C`. -/
theorem char_snd_norm_le (hφ : IsVlasovCharacteristic ω f φ) {T C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ τ ∈ Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    ‖(φ t 0 z).2‖ ≤ ‖z.2‖ + C * T := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := char_snd_sub_le hφ hE h0 ht 0 z
  rw [hφ.self, sub_zero, abs_of_nonneg ht.1] at h
  have : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC
  calc ‖(φ t 0 z).2‖ ≤ ‖(φ t 0 z).2 - z.2‖ + ‖z.2‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

/-- Velocity weight for the upper bound: `∫ (|v| + K) C e^{-c'|v|} dv < ∞`. -/
theorem lintegral_weight_exp_lt_top {C c' K : ℝ} (hC : 0 ≤ C) (hc' : 0 < c') (hK : 0 ≤ K) :
    ∫⁻ v : Pos, ENNReal.ofReal ((‖v‖ + K) * (C * Real.exp (-(c' * ‖v‖)))) < ⊤ := by
  have hint := (integrable_exp_neg_const_mul_norm (c := c' / 2) (by positivity)).const_mul
    (C * (2 / c' + K))
  refine lt_of_le_of_lt (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
  set x := ‖v‖
  have hx : 0 ≤ x := norm_nonneg _
  set e := Real.exp (-(c' / 2 * x)) with he
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have e1 : Real.exp (-(c' * x)) = e * e := by rw [he, ← Real.exp_add]; ring_nf
  have e2 : x * e ≤ 2 / c' := by
    have h1 := Real.add_one_le_exp (c' / 2 * x)
    have h2 : Real.exp (c' / 2 * x) * e = 1 := by rw [he, ← Real.exp_add]; simp
    have h3 : c' / 2 * x * e ≤ 1 := by nlinarith
    rw [le_div_iff₀ hc']; nlinarith
  have e3 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [e1]
  have h4 : C * (x * e) * e ≤ C * (2 / c') * e := by
    have := mul_le_mul_of_nonneg_left e2 hC
    nlinarith
  have h5 : C * K * e * e ≤ C * K * e := by
    have : 0 ≤ C * K * e := by positivity
    nlinarith
  calc (x + K) * (C * (e * e)) = C * (x * e) * e + C * K * e * e := by ring
    _ ≤ C * (2 / c') * e + C * K * e := add_le_add h4 h5
    _ = C * (2 / c' + K) * e := by ring

/-- **Upper bound of A.S1.5**: `q_r(z) ≤ c₂ r²` for `r ∈ (0, 1]`, from bounded fields, the
decay `f_t ≤ C e^{-c'|v|}` and Lipschitz fields on `[0, T]` (transport of `f_in`). -/
theorem visit_measure_upper {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {T C c' : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hc' : 0 < c') {K : NNReal}
    (hE : ∀ τ ∈ Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ C)
    (hLip : ∀ τ ∈ Icc 0 T, LipschitzWith K (selfField ω f τ))
    (hdec : ∀ τ ∈ Icc 0 T, ∀ w : Phase, f τ w ≤ C * Real.exp (-(c' * ‖w.2‖))) (z : Phase) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      initialMeasure fin {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} ≤
        ENNReal.ofReal (c₂ * r ^ 2) := by
  have hcont := IsVlasovCharacteristic.continuous hω hf hφ
  have hφc : ∀ t, Continuous (φ t 0) := fun t =>
    hcont.comp (by fun_prop : Continuous fun z : Phase => (t, (0 : ℝ), z))
  have hjoint : Continuous (fun p : Phase × ℝ => φ p.2 0 p.1) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => (p.2, (0 : ℝ), p.1))
  have hjoint0 : Continuous (fun p : Phase × ℝ => φ p.2 0 z) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => (p.2, (0 : ℝ), z))
  set μ := initialMeasure fin with hμ
  have : SFinite μ := by rw [hμ]; unfold initialMeasure; infer_instance
  set ν : Measure ℝ := volume.restrict (Icc 0 T) with hν
  set K0 : ℝ := ‖z.2‖ + 3 * C * T + 1 + 2 / T with hK0
  have hK0 : 0 ≤ K0 := by positivity
  set J : ENNReal := ∫⁻ v : Pos, ENNReal.ofReal ((‖v‖ + K0) * (C * Real.exp (-(c' * ‖v‖))))
  have hJ : J < ⊤ := lintegral_weight_exp_lt_top hC hc' hK0
  set B1 : ENNReal := volume (Metric.ball (0 : Pos) 1)
  have hB1 : B1 < ⊤ := measure_ball_lt_top
  have hBJ : B1 * J ≠ ⊤ := ENNReal.mul_ne_top hB1.ne hJ.ne
  refine ⟨8 * T * (B1 * J).toReal + 1, by positivity, fun r hr hr1 => ?_⟩
  -- the occupation sets
  set E : Set (Phase × ℝ) := {p | ‖(φ p.2 0 p.1).1 - (φ p.2 0 z).1‖ ≤ 2 * r} with hEdef
  have hEm : MeasurableSet E :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  set Lw : Phase → ℝ := fun z' => ‖z'.2‖ + ‖z.2‖ + 2 * C * T + 1 with hLw
  have hLwc : Continuous Lw := by fun_prop
  set occ : Phase → ENNReal := fun z' => ν (Prod.mk z' ⁻¹' E) with hocc
  have hoccm : Measurable occ := measurable_measure_prodMk_left hEm
  set F : Phase → ENNReal := fun z' =>
    ENNReal.ofReal (1 / r) * (ENNReal.ofReal (Lw z' + 2 / T) * occ z') with hF
  have hFm : Measurable F :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (hLwc.measurable.add_const _)).mul hoccm)
  -- step 1: `F ≥ 1` on the visit set
  have h1 : ∀ z' ∈ {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r}, 1 ≤ F z' := by
    rintro z' ⟨t₀, ht₀, hd⟩
    have hL : 0 < Lw z' := by simp only [hLw]; positivity
    have hw : ∀ t ∈ Icc 0 T, ‖(φ t 0 z').2 - (φ t 0 z).2‖ ≤ Lw z' := by
      intro t ht
      have a1 := char_snd_norm_le hφ hC hE ht z'
      have a2 := char_snd_norm_le hφ hC hE ht z
      calc ‖(φ t 0 z').2 - (φ t 0 z).2‖ ≤ ‖(φ t 0 z').2‖ + ‖(φ t 0 z).2‖ := norm_sub_le _ _
        _ ≤ Lw z' := by simp only [hLw]; linarith
    have hocc_ge := occupation_ge hT hL hr.le (char_rel_hasDerivAt hφ z z') hw ht₀ hd
    have hset : {t | t ∈ Icc 0 T ∧ ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ 2 * r} =
        Prod.mk z' ⁻¹' E ∩ Icc 0 T := by
      ext t; simp only [hEdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    have hoccz : occ z' = volume (Prod.mk z' ⁻¹' E ∩ Icc 0 T) := by
      simp only [hocc, hν]
      exact Measure.restrict_apply (hEm.preimage measurable_prodMk_left)
    rw [hset, ← hoccz] at hocc_ge
    have harith : 1 ≤ 1 / r * ((Lw z' + 2 / T) * min (r / Lw z') (T / 2)) := by
      have hm : r / (Lw z' + 2 / T) ≤ min (r / Lw z') (T / 2) := by
        have hpos : 0 < Lw z' + 2 / T := by positivity
        refine le_min ?_ ?_
        · exact div_le_div_of_nonneg_left hr.le hL (by linarith [show 0 < 2 / T by positivity])
        · rw [div_le_iff₀ hpos]
          have : T * (Lw z' + 2 / T) = T * Lw z' + 2 := by field_simp
          nlinarith [mul_pos hT hL]
      have hpos : 0 < Lw z' + 2 / T := by positivity
      calc (1 : ℝ) = 1 / r * ((Lw z' + 2 / T) * (r / (Lw z' + 2 / T))) := by field_simp
        _ ≤ _ := by gcongr
    calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (1 / r * ((Lw z' + 2 / T) * min (r / Lw z') (T / 2))) :=
          ENNReal.ofReal_le_ofReal harith
      _ = ENNReal.ofReal (1 / r) * (ENNReal.ofReal (Lw z' + 2 / T) *
            ENNReal.ofReal (min (r / Lw z') (T / 2))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ F z' := by simp only [hF]; gcongr
  -- step 2: Markov
  have h2 : μ {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} ≤ ∫⁻ z', F z' ∂μ := by
    have := mul_meas_ge_le_lintegral₀ hFm.aemeasurable (μ := μ) 1
    rw [one_mul] at this
    exact (measure_mono fun z' hz' => h1 z' hz').trans this
  -- step 3: Tonelli
  set g : Phase → ENNReal := fun z' => ENNReal.ofReal (Lw z' + 2 / T) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hLwc.measurable.add_const _)
  have h3 : ∫⁻ z', F z' ∂μ =
      ENNReal.ofReal (1 / r) * ∫⁻ t, ∫⁻ z', g z' * E.indicator 1 (z', t) ∂μ ∂ν := by
    simp only [hF]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hin : ∀ z', g z' * occ z' = ∫⁻ t, g z' * E.indicator 1 (z', t) ∂ν := by
      intro z'
      have hm : MeasurableSet (Prod.mk z' ⁻¹' E) := hEm.preimage measurable_prodMk_left
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      show ν (Prod.mk z' ⁻¹' E) = _
      rw [← lintegral_indicator_one hm]
      rfl
    rw [show (∫⁻ z', ENNReal.ofReal (Lw z' + 2 / T) * occ z' ∂μ) =
        ∫⁻ z', ∫⁻ t, g z' * E.indicator 1 (z', t) ∂ν ∂μ from lintegral_congr fun z' => hin z']
    refine lintegral_lintegral_swap ?_
    exact ((hgm.comp measurable_fst).mul (measurable_one.indicator hEm)).aemeasurable
  -- step 4: the inner integral at a fixed time
  have h4 : ∀ t ∈ Icc 0 T, ∫⁻ z', g z' * E.indicator 1 (z', t) ∂μ ≤
      ENNReal.ofReal ((2 * r) ^ 3) * B1 * J := by
    intro t ht
    set a := (φ t 0 z).1
    set G : Phase → ENNReal := fun w =>
      ENNReal.ofReal (‖w.2‖ + K0) * (Metric.closedBall a (2 * r)).indicator 1 w.1 with hG
    have hGm : Measurable G :=
      (ENNReal.measurable_ofReal.comp ((continuous_norm.comp continuous_snd).measurable.add_const _)).mul
        ((measurable_one.indicator Metric.isClosed_closedBall.measurableSet).comp measurable_fst)
    have hpt : ∀ z', g z' * E.indicator 1 (z', t) ≤ G (φ t 0 z') := by
      intro z'
      by_cases hz : (z', t) ∈ E
      · have hmem : (φ t 0 z').1 ∈ Metric.closedBall a (2 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
        simp only [hG, hg, Set.indicator_of_mem hz, Set.indicator_of_mem hmem, Pi.one_apply,
          mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
        have hv := char_snd_sub_le hφ hE ht h0T 0 z'
        rw [hφ.self, zero_sub, abs_neg, abs_of_nonneg ht.1] at hv
        have : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC
        have hz2 : ‖z'.2‖ ≤ ‖(φ t 0 z').2‖ + C * T := by
          calc ‖z'.2‖ ≤ ‖z'.2 - (φ t 0 z').2‖ + ‖(φ t 0 z').2‖ := norm_le_norm_sub_add _ _
            _ ≤ _ := by linarith
        simp only [hLw]; linarith
      · simp only [Set.indicator_of_notMem hz, mul_zero]; positivity
    have hmap : μ.map (φ t 0) = volume.withDensity fun w => ENNReal.ofReal (f t w) := by
      have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
      have := map_characteristic_eq_of_lipschitzOn hω hf hLip hφ (s := t) (t := 0) ht h0T
      rw [hμ, initialMeasure, ← h0]; exact this
    have hfm : Measurable fun w => ENNReal.ofReal (f t w) := by
      have : Continuous (f t) :=
        hf.contDiff.continuous.comp (by fun_prop : Continuous fun w : Phase => (t, w))
      exact ENNReal.measurable_ofReal.comp this.measurable
    calc ∫⁻ z', g z' * E.indicator 1 (z', t) ∂μ ≤ ∫⁻ z', G (φ t 0 z') ∂μ := lintegral_mono hpt
      _ = ∫⁻ w, G w ∂(μ.map (φ t 0)) := (lintegral_map hGm (hφc t).measurable).symm
      _ = ∫⁻ w, ENNReal.ofReal (f t w) * G w := by
          rw [hmap, lintegral_withDensity_eq_lintegral_mul _ hfm hGm]; rfl
      _ ≤ ∫⁻ w : Phase, (Metric.closedBall a (2 * r)).indicator 1 w.1 *
            ENNReal.ofReal ((‖w.2‖ + K0) * (C * Real.exp (-(c' * ‖w.2‖)))) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w.1 ∈ Metric.closedBall a (2 * r)
          · simp only [hG, Set.indicator_of_mem hw, Pi.one_apply, mul_one, one_mul]
            rw [ENNReal.ofReal_mul (by positivity), mul_comm]
            gcongr
            exact hdec t ht w
          · simp only [hG, Set.indicator_of_notMem hw, mul_zero, zero_mul]; exact le_rfl
      _ = volume (Metric.closedBall a (2 * r)) * J := by
          rw [Measure.volume_eq_prod, lintegral_prod_mul
            (measurable_one.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
            (by fun_prop : Measurable fun v : Pos =>
              ENNReal.ofReal ((‖v‖ + K0) * (C * Real.exp (-(c' * ‖v‖))))).aemeasurable,
            lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      _ = ENNReal.ofReal ((2 * r) ^ 3) * B1 * J := by
          rw [Measure.addHaar_closedBall volume a (by positivity), finrank_euclideanSpace_fin]
  -- step 5: assemble
  have h5 : ∫⁻ t, ∫⁻ z', g z' * E.indicator 1 (z', t) ∂μ ∂ν ≤
      ENNReal.ofReal ((2 * r) ^ 3) * B1 * J * ENNReal.ofReal T := by
    calc ∫⁻ t, ∫⁻ z', g z' * E.indicator 1 (z', t) ∂μ ∂ν
        ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal ((2 * r) ^ 3) * B1 * J := setLIntegral_mono
          measurable_const h4
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hfin' : ENNReal.ofReal ((2 * r) ^ 3) * B1 * J * ENNReal.ofReal T =
      ENNReal.ofReal ((2 * r) ^ 3 * (B1 * J).toReal * T) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hBJ, mul_assoc (ENNReal.ofReal _) B1 J]
  calc μ {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} ≤ ∫⁻ z', F z' ∂μ := h2
    _ ≤ ENNReal.ofReal (1 / r) * ENNReal.ofReal ((2 * r) ^ 3 * (B1 * J).toReal * T) := by
        rw [h3, ← hfin']; gcongr
    _ = ENNReal.ofReal (8 * T * (B1 * J).toReal * r ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal ((8 * T * (B1 * J).toReal + 1) * r ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg r])


/-- **Lower bound of A.S1.5**: `q_r(z) ≥ c₁ r²` for `r ∈ (0, 1]`. Partners with relative
velocity `≥ V₀ = 4CT + 1` stay within `r` for a time `≤ 8 r / V₀`, while at each time the
partners within `r` of `x_t(z)` with such a relative velocity have mass `≳ r³` (Liouville and
`f_in ≥ m₀ > 0` on a compact set). -/
theorem visit_measure_lower {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {T C : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) {K : NNReal} (hE : ∀ τ ∈ Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ C)
    (hLip : ∀ τ ∈ Icc 0 T, LipschitzWith K (selfField ω f τ)) (z : Phase) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c₁ * r ^ 2) ≤
        initialMeasure fin {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} := by
  have hcont := IsVlasovCharacteristic.continuous hω hf hφ
  have hφc : ∀ t, Continuous (φ t 0) := fun t =>
    hcont.comp (by fun_prop : Continuous fun z : Phase => (t, (0 : ℝ), z))
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set μ := initialMeasure fin with hμ
  have : SFinite μ := by rw [hμ]; unfold initialMeasure; infer_instance
  set ν : Measure ℝ := volume.restrict (Icc 0 T) with hν
  set V₀ : ℝ := 4 * C * T + 1 with hV₀
  have hV₀ : 0 < V₀ := by positivity
  set V₁ : ℝ := V₀ + 2 * C * T + 1 with hV₁
  obtain ⟨e, he⟩ := exists_norm_eq Pos (c := V₁) (by positivity)
  set R₂ : ℝ := ‖z.2‖ + 2 * C * T + V₁ + 1 with hR₂
  set R₁ : ℝ := ‖z.1‖ + (‖z.2‖ + C * T) * T + 1 + (R₂ + C * T) * T with hR₁
  set R : ℝ := max R₁ R₂ with hR
  have hR0 : 0 ≤ R := le_max_of_le_right (by positivity)
  obtain ⟨zm, -, hmin⟩ := (isCompact_closedBall (0 : Phase) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hfin.contDiff.continuous.continuousOn
  set m₀ := fin zm
  have hm₀ : 0 < m₀ := hfin.pos zm
  set B1 : ENNReal := volume (Metric.ball (0 : Pos) 1)
  have hB1 : B1 ≠ ⊤ := measure_ball_lt_top.ne
  have hB1' : 0 < B1.toReal := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hB1
  refine ⟨T * m₀ * B1.toReal ^ 2 * V₀ / 8, by positivity, fun r hr hr1 => ?_⟩
  set Vset := {z' | ∃ t ∈ Icc 0 T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r}
  set W : Set Phase := {z' | V₀ ≤ ‖z'.2 - z.2‖} with hWdef
  have hWm : MeasurableSet W := (isClosed_le continuous_const (by fun_prop)).measurableSet
  set E : Set (Phase × ℝ) := {p | ‖(φ p.2 0 p.1).1 - (φ p.2 0 z).1‖ ≤ r} with hEdef
  have hjoint : Continuous (fun p : Phase × ℝ => φ p.2 0 p.1) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => (p.2, (0 : ℝ), p.1))
  have hjoint0 : Continuous (fun p : Phase × ℝ => φ p.2 0 z) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => (p.2, (0 : ℝ), z))
  have hEm : MeasurableSet E := (isClosed_le (by fun_prop) continuous_const).measurableSet
  set occ : Phase → ENNReal := fun z' => ν (Prod.mk z' ⁻¹' E) with hocc
  have hoccm : Measurable occ := measurable_measure_prodMk_left hEm
  have hoccz : ∀ z', occ z' = volume {t | t ∈ Icc 0 T ∧ ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} := by
    intro z'
    have hset : {t | t ∈ Icc 0 T ∧ ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} =
        Prod.mk z' ⁻¹' E ∩ Icc 0 T := by
      ext t; simp only [hEdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hset]
    exact Measure.restrict_apply (hEm.preimage measurable_prodMk_left)
  -- (L1) fast partners: short occupation, and none unless they visit
  have hL1 : ∀ z', W.indicator 1 z' * occ z' ≤ ENNReal.ofReal (8 * r / V₀) * Vset.indicator 1 z' := by
    intro z'
    by_cases hW : z' ∈ W
    swap
    · simp only [Set.indicator_of_notMem hW, zero_mul]; positivity
    by_cases hV : z' ∈ Vset
    · simp only [Set.indicator_of_mem hW, Set.indicator_of_mem hV, Pi.one_apply, one_mul, mul_one]
      have hw0 : (φ 0 0 z').2 - (φ 0 0 z).2 = z'.2 - z.2 := by rw [hφ.self, hφ.self]
      have hnorm : V₀ ≤ ‖(φ 0 0 z').2 - (φ 0 0 z).2‖ := by rw [hw0]; exact hW
      have hne : (φ 0 0 z').2 - (φ 0 0 z).2 ≠ 0 := norm_pos_iff.1 (hV₀.trans_le hnorm)
      have hw : ∀ t ∈ Icc 0 T, ‖((φ t 0 z').2 - (φ t 0 z).2) - ((φ 0 0 z').2 - (φ 0 0 z).2)‖ ≤
          ‖(φ 0 0 z').2 - (φ 0 0 z).2‖ / 2 := by
        intro t ht
        have a1 := char_snd_sub_le hφ hE h0T ht 0 z'
        have a2 := char_snd_sub_le hφ hE h0T ht 0 z
        rw [sub_zero, abs_of_nonneg ht.1] at a1 a2
        have : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC
        calc ‖((φ t 0 z').2 - (φ t 0 z).2) - ((φ 0 0 z').2 - (φ 0 0 z).2)‖
            = ‖((φ t 0 z').2 - (φ 0 0 z').2) - ((φ t 0 z).2 - (φ 0 0 z).2)‖ := by congr 1; abel
          _ ≤ ‖(φ t 0 z').2 - (φ 0 0 z').2‖ + ‖(φ t 0 z).2 - (φ 0 0 z).2‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      have := occupation_le (char_rel_hasDerivAt hφ z z') hw hne (r := r)
      rw [hoccz]
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (by positivity) hV₀ hnorm
    · have hempty : {t | t ∈ Icc 0 T ∧ ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun ht hd => hV ⟨t, ht, hd⟩
      rw [hoccz, hempty, measure_empty, mul_zero]; positivity
  -- (L2)
  have hL2 : ∫⁻ z', W.indicator 1 z' * occ z' ∂μ ≤ ENNReal.ofReal (8 * r / V₀) * μ Vset := by
    calc ∫⁻ z', W.indicator 1 z' * occ z' ∂μ
        ≤ ∫⁻ z', ENNReal.ofReal (8 * r / V₀) * Vset.indicator 1 z' ∂μ := lintegral_mono hL1
      _ = ENNReal.ofReal (8 * r / V₀) * ∫⁻ z', Vset.indicator 1 z' ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact lintegral_indicator_one_le _
  -- (L3) Tonelli
  have hL3 : ∫⁻ z', W.indicator 1 z' * occ z' ∂μ =
      ∫⁻ t, ∫⁻ z', W.indicator 1 z' * E.indicator 1 (z', t) ∂μ ∂ν := by
    have hin : ∀ z', W.indicator 1 z' * occ z' = ∫⁻ t, W.indicator 1 z' * E.indicator 1 (z', t) ∂ν := by
      intro z'
      have hm : MeasurableSet (Prod.mk z' ⁻¹' E) := hEm.preimage measurable_prodMk_left
      have hne : W.indicator (1 : Phase → ENNReal) z' ≠ ⊤ := by
        by_cases h : z' ∈ W <;> simp [h]
      rw [lintegral_const_mul' _ _ hne]
      congr 1
      show ν (Prod.mk z' ⁻¹' E) = _
      rw [← lintegral_indicator_one hm]
      rfl
    rw [lintegral_congr hin]
    refine lintegral_lintegral_swap ?_
    exact (((measurable_one.indicator hWm).comp measurable_fst).mul
      (measurable_one.indicator hEm)).aemeasurable
  -- (L4) at each time, the fast partners within `r` have mass `≳ r³`
  have hball : ∀ (x : Pos) (ρ : ℝ), 0 ≤ ρ →
      volume (Metric.closedBall x ρ) = ENNReal.ofReal (ρ ^ 3 * B1.toReal) := by
    intro x ρ hρ
    rw [Measure.addHaar_closedBall volume x hρ, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB1]
  have hL4 : ∀ t ∈ Icc 0 T, ENNReal.ofReal (m₀ * (r ^ 3 * B1.toReal * (1 ^ 3 * B1.toReal))) ≤
      ∫⁻ z', W.indicator 1 z' * E.indicator 1 (z', t) ∂μ := by
    intro t ht
    set a := (φ t 0 z).1
    set b := (φ t 0 z).2
    set D : Set Phase := Metric.closedBall a r ×ˢ Metric.closedBall (b + e) 1 with hD
    have hDm : MeasurableSet D := measurableSet_closedBall.prod measurableSet_closedBall
    set P := φ t 0 ⁻¹' D with hP
    have hPm : MeasurableSet P := hDm.preimage (hφc t).measurable
    have hCt : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC
    have hPsub : ∀ z' ∈ P, z' ∈ W ∧ (z', t) ∈ E ∧ z' ∈ Metric.closedBall (0 : Phase) R := by
      intro z' hz'
      have hw1 : ‖(φ t 0 z').1 - a‖ ≤ r := by
        have := hz'.1; rwa [Metric.mem_closedBall, dist_eq_norm] at this
      have hw2 : ‖(φ t 0 z').2 - (b + e)‖ ≤ 1 := by
        have := hz'.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
      have hv' : ‖(φ t 0 z').2 - z'.2‖ ≤ C * T := by
        have := char_snd_sub_le hφ hE h0T ht 0 z'
        rw [hφ.self, sub_zero, abs_of_nonneg ht.1] at this; linarith
      have hvz : ‖b - z.2‖ ≤ C * T := by
        have := char_snd_sub_le hφ hE h0T ht 0 z
        rw [hφ.self, sub_zero, abs_of_nonneg ht.1] at this; linarith
      refine ⟨?_, hw1, ?_⟩
      · -- relative velocity at time `0` is at least `V₀`
        show V₀ ≤ ‖z'.2 - z.2‖
        have hsplit : e = (z'.2 - z.2) - ((φ t 0 z').2 - (b + e)) - (b - z.2) +
            ((φ t 0 z').2 - z'.2) := by abel
        have n1 := norm_add_le ((z'.2 - z.2) - ((φ t 0 z').2 - (b + e)) - (b - z.2))
          ((φ t 0 z').2 - z'.2)
        have n2 := norm_sub_le ((z'.2 - z.2) - ((φ t 0 z').2 - (b + e))) (b - z.2)
        have n3 := norm_sub_le (z'.2 - z.2) ((φ t 0 z').2 - (b + e))
        rw [← hsplit, he] at n1
        linarith
      · -- the partner starts in a fixed compact set
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        have hz'2 : ‖z'.2‖ ≤ R₂ := by
          have e1 : ‖(φ t 0 z').2‖ ≤ ‖b + e‖ + 1 := by
            calc ‖(φ t 0 z').2‖ ≤ ‖(φ t 0 z').2 - (b + e)‖ + ‖b + e‖ := norm_le_norm_sub_add _ _
              _ ≤ _ := by linarith
          have e2 : ‖b + e‖ ≤ ‖b‖ + V₁ := (norm_add_le _ _).trans (by rw [he])
          have e3 : ‖b‖ ≤ ‖z.2‖ + C * T := by
            calc ‖b‖ ≤ ‖b - z.2‖ + ‖z.2‖ := norm_le_norm_sub_add _ _
              _ ≤ _ := by linarith
          have e4 : ‖z'.2‖ ≤ ‖z'.2 - (φ t 0 z').2‖ + ‖(φ t 0 z').2‖ := norm_le_norm_sub_add _ _
          rw [norm_sub_rev] at e4
          simp only [hR₂]; linarith
        have hspeed : ∀ τ ∈ Icc 0 T, ‖(φ τ 0 z').2‖ ≤ R₂ + C * T := fun τ hτ =>
          (char_snd_norm_le hφ hC hE hτ z').trans (by linarith)
        have hx' := char_fst_sub_le hφ 0 z' hspeed h0T ht
        rw [hφ.self, sub_zero, abs_of_nonneg ht.1] at hx'
        have hx0 := char_fst_sub_le hφ 0 z (V := ‖z.2‖ + C * T)
          (fun τ hτ => char_snd_norm_le hφ hC hE hτ z) h0T ht
        rw [hφ.self, sub_zero, abs_of_nonneg ht.1] at hx0
        have hRT : (R₂ + C * T) * t ≤ (R₂ + C * T) * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have hzT : (‖z.2‖ + C * T) * t ≤ (‖z.2‖ + C * T) * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have ha : ‖a‖ ≤ ‖z.1‖ + (‖z.2‖ + C * T) * T := by
          calc ‖a‖ ≤ ‖a - z.1‖ + ‖z.1‖ := norm_le_norm_sub_add _ _
            _ ≤ _ := by linarith
        have hw1' : ‖(φ t 0 z').1‖ ≤ ‖a‖ + 1 := by
          calc ‖(φ t 0 z').1‖ ≤ ‖(φ t 0 z').1 - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
            _ ≤ _ := by linarith
        have hz'1 : ‖z'.1‖ ≤ R₁ := by
          have e4 : ‖z'.1‖ ≤ ‖z'.1 - (φ t 0 z').1‖ + ‖(φ t 0 z').1‖ := norm_le_norm_sub_add _ _
          rw [norm_sub_rev] at e4
          simp only [hR₁]; linarith
        exact max_le_max hz'1 hz'2
    calc ENNReal.ofReal (m₀ * (r ^ 3 * B1.toReal * (1 ^ 3 * B1.toReal)))
        = ENNReal.ofReal m₀ * volume P := by
          rw [hP, (measurePreserving_characteristic_of_lipschitzOn hω hf hLip hφ (s := t) (t := 0)
            ht h0T).measure_preimage hDm.nullMeasurableSet, hD, Measure.volume_eq_prod,
            Measure.prod_prod, hball _ _ hr.le, hball _ _ zero_le_one,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm₀.le]
      _ = ∫⁻ z' in P, ENNReal.ofReal m₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z' in P, ENNReal.ofReal (fin z') :=
          setLIntegral_mono (ENNReal.measurable_ofReal.comp hfin.contDiff.continuous.measurable)
            fun z' hz' => ENNReal.ofReal_le_ofReal (isMinOn_iff.1 hmin z' (hPsub z' hz').2.2)
      _ = μ P := by rw [hμ, initialMeasure, withDensity_apply _ hPm]
      _ = ∫⁻ z', P.indicator 1 z' ∂μ := (lintegral_indicator_one hPm).symm
      _ ≤ _ := by
          refine lintegral_mono fun z' => ?_
          by_cases hz' : z' ∈ P
          · obtain ⟨h1, h2, -⟩ := hPsub z' hz'
            simp only [Set.indicator_of_mem hz', Set.indicator_of_mem h1,
              Set.indicator_of_mem (show (z', t) ∈ E from h2), Pi.one_apply, mul_one, le_refl]
          · simp only [Set.indicator_of_notMem hz']; positivity
  -- (L5) integrate in time
  set Y : ℝ := m₀ * (r ^ 3 * B1.toReal * (1 ^ 3 * B1.toReal)) with hY
  have hL5 : ENNReal.ofReal (Y * T) ≤ ∫⁻ t, ∫⁻ z', W.indicator 1 z' * E.indicator 1 (z', t) ∂μ ∂ν := by
    calc ENNReal.ofReal (Y * T) = ∫⁻ t in Icc 0 T, ENNReal.ofReal Y := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hL4
  -- (L6) assemble
  calc ENNReal.ofReal (T * m₀ * B1.toReal ^ 2 * V₀ / 8 * r ^ 2)
      = ENNReal.ofReal (V₀ / (8 * r)) * ENNReal.ofReal (Y * T) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [hY]
        field_simp
    _ ≤ ENNReal.ofReal (V₀ / (8 * r)) * (ENNReal.ofReal (8 * r / V₀) * μ Vset) := by
        gcongr
        exact hL5.trans (hL3 ▸ hL2)
    _ = μ Vset := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : V₀ / (8 * r) * (8 * r / V₀) = 1 := by field_simp
        rw [this, ENNReal.ofReal_one, one_mul]


end Kinematics

end CoulombCutoff
