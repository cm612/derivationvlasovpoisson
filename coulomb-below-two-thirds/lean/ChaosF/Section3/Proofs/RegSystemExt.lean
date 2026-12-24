module

public import ChaosF.Setting.Basic

/-! # Part F, Section 3: extension of trajectories from an interval (helper for FILE 4, prefix `sv_`)

A position, velocity and acceleration given on `[0, T]` (with the derivatives within `[0, T]`) are extended to `ℝ`
with the derivative relations on all of `ℝ`, by quadratic polynomials outside `[0, T]`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Clamping to `[0, T]`. -/
noncomputable def sv_clamp (T u : ℝ) : ℝ := max 0 (min u T)

lemma sv_clamp_continuous (T : ℝ) : Continuous (sv_clamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma sv_clamp_mem {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : sv_clamp T u ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma sv_clamp_self {T u : ℝ} (hu : u ∈ Icc 0 T) : sv_clamp T u = u := by
  unfold sv_clamp
  rw [min_eq_left hu.2, max_eq_right hu.1]

lemma sv_clamp_of_le {T u : ℝ} (hu : u ≤ 0) : sv_clamp T u = 0 := by
  unfold sv_clamp
  exact max_eq_left ((min_le_left u T).trans hu)

lemma sv_clamp_of_ge {T u : ℝ} (hT : 0 ≤ T) (hu : T ≤ u) : sv_clamp T u = T := by
  unfold sv_clamp
  rw [min_eq_right hu, max_eq_right hT]

/-- The derivative of a quadratic polynomial with values in `Pos`. -/
lemma sv_poly_deriv (x0 : ℝ) (p0 v0 a0 : Pos) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p0 + (y - x0) • v0 + ((y - x0) ^ 2 / 2) • a0) (v0 + (x - x0) • a0) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - x0) 1 x := (hasDerivAt_id x).sub_const x0
  have h2 : HasDerivAt (fun y : ℝ => (y - x0) ^ 2 / 2) (x - x0) x := by
    have := (h1.mul h1).div_const 2
    convert this using 1
    · funext y
      simp only [Pi.mul_apply]
      ring
    · ring
  have h3 := h1.smul_const v0
  have h4 := h2.smul_const a0
  have h0 := hasDerivAt_const x p0
  have := (h0.add h3).add h4
  convert this using 1
  simp

/-- Gluing: a function with derivative `f'` within two sets whose union is a neighbourhood has derivative `f'`. -/
lemma sv_glue {f : ℝ → Pos} {f' : Pos} {x : ℝ} {s t : Set ℝ} (hs : HasDerivWithinAt f f' s x)
    (ht : HasDerivWithinAt f f' t x) (hst : s ∪ t ∈ 𝓝 x) : HasDerivAt f f' x :=
  (hs.union ht).hasDerivAt hst

lemma sv_lin_deriv (x0 : ℝ) (v0 a0 : Pos) (x : ℝ) : HasDerivAt (fun y : ℝ => v0 + (y - x0) • a0) a0 x := by
  have h1 : HasDerivAt (fun y : ℝ => y - x0) 1 x := (hasDerivAt_id x).sub_const x0
  have := (h1.smul_const a0).const_add v0
  simpa using this

lemma sv_extend {T : ℝ} (hT : 0 < T) (p v a : ℝ → Pos)
    (hp : ∀ u ∈ Icc 0 T, HasDerivWithinAt p (v u) (Icc 0 T) u)
    (hv : ∀ u ∈ Icc 0 T, HasDerivWithinAt v (a u) (Icc 0 T) u)
    (ha : ContinuousOn a (Icc 0 T)) :
    ∃ P V A : ℝ → Pos, (∀ u, HasDerivAt P (V u) u) ∧ (∀ u, HasDerivAt V (A u) u) ∧ Continuous A ∧
      ∀ u ∈ Icc 0 T, P u = p u ∧ V u = v u ∧ A u = a u := by
  have hT0 : (0 : ℝ) ≤ T := hT.le
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → Pos, P = fun u => p (sv_clamp T u) + (u - sv_clamp T u) • v (sv_clamp T u)
      + ((u - sv_clamp T u) ^ 2 / 2) • a (sv_clamp T u) := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → Pos, V = fun u => v (sv_clamp T u) + (u - sv_clamp T u) • a (sv_clamp T u) :=
    ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → Pos, A = fun u => a (sv_clamp T u) := ⟨_, rfl⟩
  have hMemb : ∀ x ∈ Icc 0 T, P x = p x ∧ V x = v x ∧ A x = a x := by
    intro x hx
    have hc := sv_clamp_self hx
    refine ⟨?_, ?_, ?_⟩ <;> simp [hPdef, hVdef, hAdef, hc]
  have hL : ∀ x ≤ 0, P x = p 0 + (x - 0) • v 0 + ((x - 0) ^ 2 / 2) • a 0 ∧ V x = v 0 + (x - 0) • a 0 := by
    intro x hx
    have hc := sv_clamp_of_le (T := T) hx
    refine ⟨?_, ?_⟩ <;> simp [hPdef, hVdef, hc]
  have hR : ∀ x, T ≤ x → P x = p T + (x - T) • v T + ((x - T) ^ 2 / 2) • a T ∧ V x = v T + (x - T) • a T := by
    intro x hx
    have hc := sv_clamp_of_ge hT0 hx
    refine ⟨?_, ?_⟩ <;> simp [hPdef, hVdef, hc]
  -- derivative of the position
  have hPd : ∀ u, HasDerivAt P (V u) u := by
    intro u
    rcases lt_trichotomy u 0 with h0 | h0 | h0
    · have e : P =ᶠ[𝓝 u] fun y => p 0 + (y - 0) • v 0 + ((y - 0) ^ 2 / 2) • a 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds h0) fun x hx => (hL x hx.le).1
      rw [(hL u h0.le).2]
      exact (sv_poly_deriv 0 (p 0) (v 0) (a 0) u).congr_of_eventuallyEq e
    · subst h0
      rw [show V 0 = v 0 by simpa using (hL 0 le_rfl).2]
      have h1 : HasDerivWithinAt P (v 0) (Iic 0) 0 := by
        have := (sv_poly_deriv 0 (p 0) (v 0) (a 0) 0).hasDerivWithinAt (s := Iic 0)
        have e0 : v 0 + ((0 : ℝ) - 0) • a 0 = v 0 := by simp
        rw [e0] at this
        exact this.congr (fun y hy => (hL y hy).1) (hL 0 le_rfl).1
      have h2 : HasDerivWithinAt P (v 0) (Icc 0 T) 0 :=
        (hp 0 ⟨le_rfl, hT0⟩).congr (fun y hy => (hMemb y hy).1) (hMemb 0 ⟨le_rfl, hT0⟩).1
      refine sv_glue h1 h2 ?_
      refine Filter.mem_of_superset (Iio_mem_nhds hT) fun x hx => ?_
      rcases le_total x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx0, hx.le⟩
    · rcases lt_trichotomy u T with hT' | hT' | hT'
      · have hu : u ∈ Icc 0 T := ⟨h0.le, hT'.le⟩
        have e : P =ᶠ[𝓝 u] p :=
          Filter.eventually_of_mem (Ioo_mem_nhds h0 hT') fun x hx => (hMemb x ⟨hx.1.le, hx.2.le⟩).1
        have hd : HasDerivAt p (v u) u := (hp u hu).hasDerivAt (Icc_mem_nhds h0 hT')
        rw [(hMemb u hu).2.1]
        exact hd.congr_of_eventuallyEq e
      · rw [hT', show V T = v T by simpa using (hR T le_rfl).2]
        have h1 : HasDerivWithinAt P (v T) (Icc 0 T) T :=
          (hp T ⟨hT0, le_rfl⟩).congr (fun y hy => (hMemb y hy).1) (hMemb T ⟨hT0, le_rfl⟩).1
        have h2 : HasDerivWithinAt P (v T) (Ici T) T := by
          have := (sv_poly_deriv T (p T) (v T) (a T) T).hasDerivWithinAt (s := Ici T)
          have eT : v T + ((T : ℝ) - T) • a T = v T := by simp
          rw [eT] at this
          exact this.congr (fun y hy => (hR y hy).1) (hR T le_rfl).1
        refine sv_glue h1 h2 ?_
        refine Filter.mem_of_superset (Ioi_mem_nhds hT) fun x hx => ?_
        rcases le_total x T with hx0 | hx0
        · exact Or.inl ⟨hx.le, hx0⟩
        · exact Or.inr hx0
      · have e : P =ᶠ[𝓝 u] fun y => p T + (y - T) • v T + ((y - T) ^ 2 / 2) • a T :=
          Filter.eventually_of_mem (Ioi_mem_nhds hT') fun x hx => (hR x hx.le).1
        rw [(hR u hT'.le).2]
        exact (sv_poly_deriv T (p T) (v T) (a T) u).congr_of_eventuallyEq e
  -- derivative of the velocity
  have hVd : ∀ u, HasDerivAt V (A u) u := by
    intro u
    rcases lt_trichotomy u 0 with h0 | h0 | h0
    · have hAu : A u = a 0 := by simp [hAdef, sv_clamp_of_le h0.le]
      have e : V =ᶠ[𝓝 u] fun y => v 0 + (y - 0) • a 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds h0) fun x hx => (hL x hx.le).2
      rw [hAu]
      exact (sv_lin_deriv 0 (v 0) (a 0) u).congr_of_eventuallyEq e
    · subst h0
      have hAu : A 0 = a 0 := by simp [hAdef, sv_clamp_self (T := T) ⟨le_rfl, hT0⟩]
      rw [hAu]
      have h1 : HasDerivWithinAt V (a 0) (Iic 0) 0 :=
        (sv_lin_deriv 0 (v 0) (a 0) 0).hasDerivWithinAt.congr (fun y hy => (hL y hy).2) (hL 0 le_rfl).2
      have h2 : HasDerivWithinAt V (a 0) (Icc 0 T) 0 :=
        (hv 0 ⟨le_rfl, hT0⟩).congr (fun y hy => (hMemb y hy).2.1) (hMemb 0 ⟨le_rfl, hT0⟩).2.1
      refine sv_glue h1 h2 ?_
      refine Filter.mem_of_superset (Iio_mem_nhds hT) fun x hx => ?_
      rcases le_total x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx0, hx.le⟩
    · rcases lt_trichotomy u T with hT' | hT' | hT'
      · have hu : u ∈ Icc 0 T := ⟨h0.le, hT'.le⟩
        have hAu : A u = a u := by simp [hAdef, sv_clamp_self hu]
        have e : V =ᶠ[𝓝 u] v :=
          Filter.eventually_of_mem (Ioo_mem_nhds h0 hT') fun x hx => (hMemb x ⟨hx.1.le, hx.2.le⟩).2.1
        have hd : HasDerivAt v (a u) u := (hv u hu).hasDerivAt (Icc_mem_nhds h0 hT')
        rw [hAu]
        exact hd.congr_of_eventuallyEq e
      · have hAu : A T = a T := by simp [hAdef, sv_clamp_self (T := T) ⟨hT0, le_rfl⟩]
        rw [hT', hAu]
        have h1 : HasDerivWithinAt V (a T) (Icc 0 T) T :=
          (hv T ⟨hT0, le_rfl⟩).congr (fun y hy => (hMemb y hy).2.1) (hMemb T ⟨hT0, le_rfl⟩).2.1
        have h2 : HasDerivWithinAt V (a T) (Ici T) T :=
          (sv_lin_deriv T (v T) (a T) T).hasDerivWithinAt.congr (fun y hy => (hR y hy).2) (hR T le_rfl).2
        refine sv_glue h1 h2 ?_
        refine Filter.mem_of_superset (Ioi_mem_nhds hT) fun x hx => ?_
        rcases le_total x T with hx0 | hx0
        · exact Or.inl ⟨hx.le, hx0⟩
        · exact Or.inr hx0
      · have hAu : A u = a T := by simp [hAdef, sv_clamp_of_ge hT0 hT'.le]
        have e : V =ᶠ[𝓝 u] fun y => v T + (y - T) • a T :=
          Filter.eventually_of_mem (Ioi_mem_nhds hT') fun x hx => (hR x hx.le).2
        rw [hAu]
        exact (sv_lin_deriv T (v T) (a T) u).congr_of_eventuallyEq e
  have hAc : Continuous A := by
    rw [hAdef]
    exact ha.comp_continuous (sv_clamp_continuous T) (fun u => sv_clamp_mem hT0 u)
  exact ⟨P, V, A, hPd, hVd, hAc, hMemb⟩

end ChaosF.Proofs
