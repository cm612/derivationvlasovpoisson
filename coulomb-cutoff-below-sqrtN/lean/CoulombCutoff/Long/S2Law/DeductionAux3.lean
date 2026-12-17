module

public import CoulombCutoff.Long.S2Law.DeductionAux2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary facts for the deduction of Theorem 1 relative to `g` (rev3 §2.3): one trajectory

Part of node B.2.12 (rev3 L700-733): the deterministic part of the proof of Theorem 1 from
Propositions 5 and 6, for one trajectory `t ↦ Z(t)` on which all the (probabilistic) good
events hold.

* `exists_first_hit`: first time a continuous function reaches a level;
* `gronwall_integral_le`: `u ≤ a + C ∫₀ᵗ (q + u)` on `[0, b]` gives `u ≤ (a + q) e^{Ct} - q`;
* `sub_le_of_exceptional_times`: integration of `|λ̇ - Q| ≤ b(t)` off an exceptional set of
  measure `≤ η` (the analogue of rev4 `increment_bound_of_exceptional_times` with a
  time-dependent bound);
* `lower_le_of_mesh`: a lower bound at the points of a mesh propagates, up to `L h`;
* `trajectory_core`: the deterministic core of rev3 L700-733: stop when `λ` reaches `Bp`; before
  the stop the trajectories are close (Proposition 6), hence `eq:occ` holds; at good times
  `|λ̇ - 𝔇_N P| ≤ C(2p + λ₊) + R` (`eq:fixed` with `A = 2 + ⌊λ₊/p⌋`), `|P| ≪ p` (mesh) and
  `∫ R ≪ p`; integration gives `λ(t)₊ ≤ p + C ∫₀ᵗ (2p + λ₊)`, Gronwall gives
  `λ₊ ≤ 3 p e^{CT} < Bp` with `B = 4 e^{(1+C)T}`, so the stop does not occur; the lower bound
  `λ ≥ -2p` comes from a mesh.

Differs from the paper: the stopping time is the first hitting time of `Bp`, handled
pathwise (no stopping-time machinery); the time integral of the exceptional times is bounded
by `(sup |λ̇| + sup |Q|) η` (the paper's "negligible by the polynomial bounds").

Main declarations: `trajectory_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- First hitting time (B.2.12): if `g` is continuous on `[a, b]`, `g a < r` and `r ≤ g t` for
some `t ∈ [a, b]`, there is a first `t₁ ∈ [a, b]` with `g t₁ = r`, and `g < r` on `[a, t₁)`. -/
theorem exists_first_hit {g : ℝ → ℝ} {a b r : ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (ha : g a < r) (h : ∃ t ∈ Set.Icc a b, r ≤ g t) :
    ∃ t₁ ∈ Set.Icc a b, g t₁ = r ∧ ∀ u ∈ Set.Ico a t₁, g u < r := by
  obtain ⟨t, ht, htr⟩ := h
  set S : Set ℝ := Set.Icc a b ∩ g ⁻¹' Set.Ici r with hS
  have hSc : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t, ht, htr⟩
  have hSbdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  have h1 : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  have hlow : ∀ u ∈ S, sInf S ≤ u := fun u hu => csInf_le hSbdd hu
  have hbefore : ∀ u ∈ Set.Ico a (sInf S), g u < r := by
    intro u hu
    by_contra hcon
    push Not at hcon
    exact absurd (hlow u ⟨⟨hu.1, hu.2.le.trans h1.1.2⟩, hcon⟩) (not_le.2 hu.2)
  refine ⟨sInf S, h1.1, ?_, hbefore⟩
  have ha1 : a ≤ sInf S := h1.1.1
  obtain ⟨u, hu, hur⟩ := intermediate_value_Icc ha1 (hg.mono (Set.Icc_subset_Icc_right h1.1.2))
    (show r ∈ Set.Icc (g a) (g (sInf S)) from ⟨ha.le, h1.2⟩)
  have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans h1.1.2⟩, by
    simp only [Set.mem_preimage, Set.mem_Ici]; exact hur.ge⟩
  have : u = sInf S := le_antisymm hu.2 (hlow u huS)
  rw [← this]; exact hur

/-- Gronwall in integral form (B.2.12): for a continuous `u` and `C > 0`, if
`u t ≤ a + C ∫₀ᵗ (q + u)` on `[0, b]` then `u t ≤ (a + q) e^{Ct} - q` there. -/
theorem gronwall_integral_le {u : ℝ → ℝ} (hu : Continuous u) {a q C b : ℝ} (hC : 0 < C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) b, u t ≤ a + C * ∫ s in (0 : ℝ)..t, (q + u s)) :
    ∀ t ∈ Set.Icc (0 : ℝ) b, u t ≤ (a + q) * Real.exp (C * t) - q := by
  set W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (q + u s) with hW
  have hcont : Continuous (fun s => q + u s) := continuous_const.add hu
  have hWd : ∀ x, HasDerivAt W (q + u x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hWc : ContinuousOn W (Set.Icc 0 b) := fun x _ => (hWd x).continuousAt.continuousWithinAt
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := W) (f' := fun x => q + u x)
    (δ := 0) (K := C) (ε := q + a) hWc
    (fun x _ r hr => ((hWd x).hasDerivWithinAt.liminf_right_slope_le hr).mono
      fun z hz => by rwa [slope_def_field, div_eq_inv_mul] at hz)
    (by simp [hW])
    (fun x hx => by
      have := h x (Set.Ico_subset_Icc_self hx)
      simp only [hW] at this ⊢
      linarith)
  intro t ht
  have h1 := hgr t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hC.ne'] at h1
  simp only [zero_mul, zero_add] at h1
  have h2 := h t ht
  calc u t ≤ a + C * W t := h2
    _ ≤ a + C * ((q + a) / C * (Real.exp (C * t) - 1)) := by gcongr
    _ = (a + q) * Real.exp (C * t) - q := by field_simp; ring

/-- Integration off exceptional times (B.2.12): if `g' = ġ` on `[0, t]`, `|g'| ≤ L`,
`q t - q 0 = ∫₀ᵗ Q̃` with `|Q̃| ≤ L_q`, and `|g' - Q̃| ≤ b` off a measurable set `E` of measure
`≤ η`, with `b ≥ 0` integrable, then `g t - g 0 ≤ (q t - q 0) + (∫₀ᵗ b) + (L + L_q) η`. -/
theorem sub_le_of_exceptional_times {g g' q Qt bnd : ℝ → ℝ} {t L Lq η : ℝ} (ht : 0 ≤ t)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' u) u)
    (hgL : ∀ u ∈ Set.Icc (0 : ℝ) t, |g' u| ≤ L)
    (hQint : IntervalIntegrable Qt volume 0 t) (hq : q t - q 0 = ∫ r in (0 : ℝ)..t, Qt r)
    (hQL : ∀ u ∈ Set.Icc (0 : ℝ) t, |Qt u| ≤ Lq)
    (hbint : IntervalIntegrable bnd volume 0 t) {E : Set ℝ} (hE : MeasurableSet E)
    (hEη : volume E ≤ ENNReal.ofReal η) (hη : 0 ≤ η)
    (hgood : ∀ u ∈ Set.Icc (0 : ℝ) t, u ∉ E → |g' u - Qt u| ≤ bnd u)
    (hb0 : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ bnd u) :
    g t - g 0 ≤ (q t - q 0) + (∫ r in (0 : ℝ)..t, bnd r) + (L + Lq) * η := by
  have hcongr : ∀ u ∈ Set.Icc (0 : ℝ) t, g' u = deriv g u := fun u hu => (hg u hu).deriv.symm
  have hmeas : AEStronglyMeasurable g' (volume.restrict (Set.Ioc 0 t)) := by
    have h1 : AEStronglyMeasurable (deriv g) (volume.restrict (Set.Ioc 0 t)) :=
      (measurable_deriv g).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hcongr u ⟨hu.1.le, hu.2⟩).symm
  have hg'int : IntervalIntegrable g' volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine Integrable.of_bound (C := L) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa using hgL u ⟨hu.1.le, hu.2⟩
  have hFTC : g t - g 0 = ∫ r in (0 : ℝ)..t, g' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hg u (by rwa [Set.uIcc_of_le ht] at hu)) hg'int).symm
  have hdiff : (g t - g 0) - (q t - q 0) = ∫ r in (0 : ℝ)..t, (g' r - Qt r) := by
    rw [hFTC, hq, intervalIntegral.integral_sub hg'int hQint]
  have hind : IntervalIntegrable (fun u => (L + Lq) * E.indicator (fun _ => (1 : ℝ)) u)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc 0 t))).indicator hE).const_mul _
  have hle : ∫ r in (0 : ℝ)..t, (g' r - Qt r) ≤
      ∫ r in (0 : ℝ)..t, (bnd r + (L + Lq) * E.indicator (fun _ => (1 : ℝ)) r) := by
    refine intervalIntegral.integral_mono_on ht (hg'int.sub hQint) (hbint.add hind) fun u hu => ?_
    by_cases huE : u ∈ E
    · simp only [Set.indicator_of_mem huE, mul_one]
      have h1 := hgL u hu
      have h2 := hQL u hu
      have h3 := hb0 u hu
      have := abs_sub (g' u) (Qt u)
      have := le_abs_self (g' u - Qt u)
      linarith
    · simp only [Set.indicator_of_notMem huE, mul_zero, add_zero]
      exact (le_abs_self _).trans (hgood u hu huE)
  have hIE : ∫ r in (0 : ℝ)..t, (L + Lq) * E.indicator (fun _ => (1 : ℝ)) r ≤ (L + Lq) * η := by
    have hL0 : 0 ≤ L + Lq := by
      have h1 := hgL 0 ⟨le_rfl, ht⟩
      have h2 := hQL 0 ⟨le_rfl, ht⟩
      linarith [abs_nonneg (g' 0), abs_nonneg (Qt 0)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
      integral_indicator hE]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    simp only [integral_const, smul_eq_mul, mul_one]
    have h1 : (volume.restrict (Set.Ioc 0 t)).restrict E Set.univ ≤ ENNReal.ofReal η := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Measure.restrict_apply hE]
      exact (measure_mono Set.inter_subset_left).trans hEη
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hη] at h2
  have hsplit : ∫ r in (0 : ℝ)..t, (bnd r + (L + Lq) * E.indicator (fun _ => (1 : ℝ)) r) =
      (∫ r in (0 : ℝ)..t, bnd r) +
        ∫ r in (0 : ℝ)..t, (L + Lq) * E.indicator (fun _ => (1 : ℝ)) r :=
    intervalIntegral.integral_add hbint hind
  linarith

/-- A lower bound at mesh points propagates (B.2.12): if `|ġ| ≤ L` on `[0, b]` and
`-p ≤ g(m h)` at every mesh point `m h ≤ b`, then `-p - L h ≤ g` on `[0, b]`. -/
theorem lower_le_of_mesh {g g' : ℝ → ℝ} {b h L p : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) b, HasDerivAt g (g' u) u)
    (hgL : ∀ u ∈ Set.Icc (0 : ℝ) b, |g' u| ≤ L)
    (hmesh : ∀ m : ℕ, (m : ℝ) * h ≤ b → -p ≤ g (m * h)) :
    ∀ u ∈ Set.Icc (0 : ℝ) b, -p - L * h ≤ g u := by
  intro u hu
  set m : ℕ := ⌊u / h⌋₊ with hm
  have h0 : 0 ≤ u / h := div_nonneg hu.1 hh.le
  have h1 : (m : ℝ) ≤ u / h := Nat.floor_le h0
  have h2 : u / h < m + 1 := Nat.lt_floor_add_one _
  have hm1 : (m : ℝ) * h ≤ u := by rwa [le_div_iff₀ hh] at h1
  have hm2 : u < (m + 1) * h := by rwa [div_lt_iff₀ hh] at h2
  have hm0 : (0 : ℝ) ≤ m * h := by positivity
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := L)
    (s := Set.Icc ((m : ℝ) * h) u)
    (fun s hs => (hg s ⟨hm0.trans hs.1, hs.2.trans hu.2⟩).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hgL s ⟨hm0.trans hs.1, hs.2.trans hu.2⟩)
    (convex_Icc _ _) (x := (m : ℝ) * h) (y := u) ⟨le_rfl, hm1⟩ ⟨hm1, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hm1)] at hmv
  have hlen : L * (u - m * h) ≤ L * h := mul_le_mul_of_nonneg_left (by linarith) hL
  have := hmesh m (hm1.trans hu.2)
  have := neg_abs_le (g u - g (m * h))
  linarith

/-- **The deterministic core of rev3 L700-733** (B.2.12), for one trajectory. Data: `λ` with
derivative `λ̇` (`|λ̇| ≤ L`), `P(t) = P(t, Z(t))` with increments `∫ Q̃` (`|Q̃| ≤ L_q`),
`R̃ ≥ 0`, predicates `close t` (`d(Z_i(t), Z̄_i(t)) ≤ C η`) and `occ t` (`eq:occ` at `Z(t)`), and an
exceptional set `E` of times of measure `≤ η`. Hypotheses (the good events):
Proposition 6 (`close` up to the first time `λ` reaches `Bp`), `close → occ`, the `R`-clause of
Proposition 5 (`∫₀^{t_s} R̃ ≤ ρ` up to `t_s` with `λ ≤ Bp` and `close`), `|P| ≤ δ` at the
mesh points `m h` with `occ` and `λ ≤ Bp`, `eq:fixed` with `A = 2 + ⌊λ₊/p⌋` off `E`
(`|λ̇ - Q̃| ≤ C(2p + λ₊) + R̃`), `λ ≥ -p` at the mesh points `m h'`, `λ(0) ≤ c₀`, and the
smallness `c₀ + 4δ + ρ + (L + L_q)η ≤ p`, `L_q h ≤ δ`, `L h' ≤ p`. Conclusion, with
`B = 4 e^{(1+C)T}`: `close t` and `|λ(t)| ≤ B p` on `[0, T]`. -/
theorem trajectory_core {lam lam' pP Qt Rt : ℝ → ℝ} {close occ : ℝ → Prop} {E : Set ℝ}
    {T p B Cc c0 δ ρ L Lq η h h' : ℝ}
    (hT : 0 ≤ T) (hp : 0 < p) (hCc : 0 < Cc) (hB : B = 4 * Real.exp ((1 + Cc) * T))
    (hder : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt lam (lam' t) t)
    (hlamL : ∀ t ∈ Set.Icc (0 : ℝ) T, |lam' t| ≤ L)
    (hPint : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
      IntervalIntegrable Qt volume s t ∧ pP t - pP s = ∫ r in s..t, Qt r)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, |Qt t| ≤ Lq)
    (hR0 : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Rt t)
    (hRint : ∀ t ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable Rt volume 0 t)
    (hpaths : ∀ t ∈ Set.Icc (0 : ℝ) T, (∀ s ∈ Set.Ico (0 : ℝ) t, lam s < B * p) → close t)
    (hocc : ∀ t ∈ Set.Icc (0 : ℝ) T, close t → occ t)
    (hRbd : ∀ ts ∈ Set.Icc (0 : ℝ) T, (∀ t ∈ Set.Icc (0 : ℝ) ts, lam t ≤ B * p ∧ close t) →
      ∫ t in (0 : ℝ)..ts, Rt t ≤ ρ)
    (hmesh : ∀ m : ℕ, (m : ℝ) * h ≤ T → occ (m * h) → lam (m * h) ≤ B * p →
      |pP (m * h)| ≤ δ)
    (hEm : MeasurableSet E) (hEη : volume E ≤ ENNReal.ofReal η) (hη : 0 ≤ η)
    (hgood : ∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ E → occ t → lam t ≤ B * p →
      |lam' t - Qt t| ≤ Cc * (2 * p + max (lam t) 0) + Rt t)
    (hlow : ∀ m : ℕ, (m : ℝ) * h' ≤ T → -p ≤ lam (m * h'))
    (h0 : lam 0 ≤ c0) (hρ : 0 ≤ ρ)
    (hh : 0 < h) (hh' : 0 < h') (hLqh : Lq * h ≤ δ) (hLh : L * h' ≤ p)
    (hsmall : c0 + 4 * δ + ρ + (L + Lq) * η ≤ p) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, close t ∧ |lam t| ≤ B * p := by
  intro t₀ ht₀
  have hT0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hLq0 : 0 ≤ Lq := (abs_nonneg _).trans (hQ 0 hT0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hlamL 0 hT0)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hLqh
  have hexp1 : 1 ≤ Real.exp ((1 + Cc) * T) := Real.one_le_exp (by positivity)
  have hB4 : 4 ≤ B := by rw [hB]; linarith
  have hlamc : ContinuousOn lam (Set.Icc 0 T) := fun s hs =>
    (hder s hs).continuousAt.continuousWithinAt
  have hLη : 0 ≤ (L + Lq) * η := by positivity
  have hc0p : c0 ≤ p := by linarith
  have hlam0 : lam 0 < B * p := by nlinarith
  have hexpB : 3 * p * Real.exp (Cc * T) < B * p := by
    have h1 : Real.exp (Cc * T) ≤ Real.exp ((1 + Cc) * T) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := Real.exp_pos (Cc * T)
    rw [hB]; nlinarith
  -- the core claim on a stopped interval `[0, b]`
  have key : ∀ b ∈ Set.Icc (0 : ℝ) T, (∀ s ∈ Set.Ico (0 : ℝ) b, lam s < B * p) →
      lam b ≤ B * p → ∀ t ∈ Set.Icc (0 : ℝ) b, close t ∧ lam t ≤ 3 * p * Real.exp (Cc * T) := by
    intro b hb hbefore hbB
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) b, lam t ≤ B * p := fun t ht => by
      rcases ht.2.lt_or_eq with h | h
      · exact (hbefore t ⟨ht.1, h⟩).le
      · rw [h]; exact hbB
    have hIT : ∀ t ∈ Set.Icc (0 : ℝ) b, t ∈ Set.Icc (0 : ℝ) T := fun t ht =>
      ⟨ht.1, ht.2.trans hb.2⟩
    have hcl : ∀ t ∈ Set.Icc (0 : ℝ) b, close t := fun t ht =>
      hpaths t (hIT t ht) fun s hs => hbefore s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hoc : ∀ t ∈ Set.Icc (0 : ℝ) b, occ t := fun t ht => hocc t (hIT t ht) (hcl t ht)
    -- `|P| ≤ δ + L_q h` on `[0, b]` (mesh)
    have hPb : ∀ u ∈ Set.Icc (0 : ℝ) b, |pP u| ≤ δ + Lq * h :=
      abs_le_of_mesh (g := pP) (Qt := Qt) (a := 0) (b := b) hh hLq0
        (fun x hx y hy => hPint x (hIT x hx) y ⟨hy.1, hy.2.trans hb.2⟩)
        (fun u hu => hQ u (hIT u hu))
        (fun m hm => by
          rw [zero_add] at hm ⊢
          have hmI : (m : ℝ) * h ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, hm⟩
          exact hmesh m (hm.trans hb.2) (hoc _ hmI) (hle _ hmI))
    -- the continuous extension of `λ₊` from `[0, b]`
    set u : ℝ → ℝ := fun s => max (lam (Set.projIcc 0 b hb.1 s)) 0 with hu
    have huc : Continuous u := by
      refine Continuous.max ?_ continuous_const
      exact (hlamc.mono (Set.Icc_subset_Icc_right hb.2)).comp_continuous
        (continuous_subtypeVal.comp continuous_projIcc) (fun x => (Set.projIcc 0 b hb.1 x).2)
    have hueq : ∀ s ∈ Set.Icc (0 : ℝ) b, u s = max (lam s) 0 := fun s hs => by
      simp only [hu, Set.projIcc_of_mem hb.1 hs]
    -- the integral inequality
    have hint : ∀ t ∈ Set.Icc (0 : ℝ) b, u t ≤ p + Cc * ∫ s in (0 : ℝ)..t, (2 * p + u s) := by
      intro t ht
      have htT := hIT t ht
      have hsub : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ Set.Icc (0 : ℝ) b := fun s hs =>
        ⟨hs.1, hs.2.trans ht.2⟩
      have hcu : ContinuousOn (fun s => Cc * (2 * p + u s)) (Set.uIcc 0 t) :=
        (continuous_const.mul (continuous_const.add huc)).continuousOn
      have hbint : IntervalIntegrable (fun s => Cc * (2 * p + u s) + Rt s) volume 0 t :=
        hcu.intervalIntegrable.add (hRint t htT)
      obtain ⟨hQint, hqeq⟩ := hPint 0 hT0 t htT
      have hinc := sub_le_of_exceptional_times (g := lam) (g' := lam') (q := pP) (Qt := Qt)
        (bnd := fun s => Cc * (2 * p + u s) + Rt s) (t := t) (L := L) (Lq := Lq) (η := η) ht.1
        (fun s hs => hder s (hIT s (hsub s hs))) (fun s hs => hlamL s (hIT s (hsub s hs)))
        hQint hqeq (fun s hs => hQ s (hIT s (hsub s hs))) hbint hEm hEη hη
        (fun s hs hsE => by
          rw [hueq s (hsub s hs)]
          exact hgood s (hIT s (hsub s hs)) hsE (hoc s (hsub s hs)) (hle s (hsub s hs)))
        (fun s hs => by
          have := hR0 s (hIT s (hsub s hs))
          have : 0 ≤ u s := le_max_right _ _
          positivity)
      have hsplit : ∫ s in (0 : ℝ)..t, (Cc * (2 * p + u s) + Rt s) =
          Cc * (∫ s in (0 : ℝ)..t, (2 * p + u s)) + ∫ s in (0 : ℝ)..t, Rt s := by
        rw [intervalIntegral.integral_add hcu.intervalIntegrable (hRint t htT),
          intervalIntegral.integral_const_mul]
      have hRt : ∫ s in (0 : ℝ)..t, Rt s ≤ ρ :=
        hRbd t htT fun s hs => ⟨hle s (hsub s hs), hcl s (hsub s hs)⟩
      have hP1 := hPb t ht
      have hP0 := hPb 0 ⟨le_rfl, hb.1⟩
      have hPd : pP t - pP 0 ≤ 4 * δ := by
        have := abs_sub_le_iff.1 (abs_sub (pP t) (pP 0))
        have h1 := le_abs_self (pP t)
        have h2 := neg_abs_le (pP 0)
        linarith
      have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t, (2 * p + u s) :=
        intervalIntegral.integral_nonneg ht.1 fun s _ => by
          have : 0 ≤ u s := le_max_right _ _
          positivity
      have hlt : lam t ≤ p + Cc * ∫ s in (0 : ℝ)..t, (2 * p + u s) := by
        rw [hsplit] at hinc
        linarith
      rw [hueq t ht]
      refine max_le hlt ?_
      positivity
    have hgr := gronwall_integral_le huc hCc hint
    intro t ht
    refine ⟨hcl t ht, ?_⟩
    have h1 := hgr t ht
    have h2 : Real.exp (Cc * t) ≤ Real.exp (Cc * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hb.2) hCc.le)
    have h3 : lam t ≤ u t := by rw [hueq t ht]; exact le_max_left _ _
    nlinarith
  by_cases hhit : ∃ t ∈ Set.Icc (0 : ℝ) T, B * p ≤ lam t
  · exfalso
    obtain ⟨t₁, ht₁, ht₁eq, ht₁b⟩ := exists_first_hit hlamc hlam0 hhit
    have := (key t₁ ht₁ ht₁b ht₁eq.le t₁ ⟨ht₁.1, le_rfl⟩).2
    linarith
  · push Not at hhit
    have hk := key T ⟨hT, le_rfl⟩ (fun s hs => hhit s ⟨hs.1, hs.2.le⟩) (hhit T ⟨hT, le_rfl⟩).le
    refine ⟨(hk t₀ ht₀).1, abs_le.2 ⟨?_, (hhit t₀ ht₀).le⟩⟩
    have := lower_le_of_mesh hh' hL0 hder hlamL hlow t₀ ht₀
    nlinarith

end CoulombCutoff
