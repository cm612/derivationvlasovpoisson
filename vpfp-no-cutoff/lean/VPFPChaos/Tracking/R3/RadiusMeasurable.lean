module

public import VPFPChaos.Tracking.R3.FieldDefect
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Finset.Max

/-!
# Block R3: measurability of the stopping radii and their consequences

As functions of the configuration `X`, the stopping radius `trkR1Radius` is
lower semicontinuous, `trkR1Lambda` and `trkR1U` are Borel measurable.
Consequently, along continuous paths they are measurable in time.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.R1

/-- The stopping radius `X ↦ trkR1Radius M ℓ N X i` is lower semicontinuous. -/
lemma trkR3_radius_lsc {M ℓ : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) :
    LowerSemicontinuous fun X : Fin N → Pos => trkR1Radius M ℓ N X i := by
  rw [lowerSemicontinuous_iff]
  intro X
  rw [lowerSemicontinuousAt_iff]
  intro y hy
  unfold trkR1Radius at hy ⊢
  by_cases hyℓ : y < ℓ
  · exact Filter.Eventually.of_forall (fun X' => lt_of_lt_of_le hyℓ (le_max_left _ _))
  · have hy' : y < sSup (trkR1_radiusSet M N X i) := by
      have hyle : ℓ ≤ y := le_of_not_gt hyℓ
      have hmax : y < max ℓ (sSup (trkR1_radiusSet M N X i)) := hy
      exact (lt_max_iff.mp hmax).resolve_left (not_lt_of_ge hyle)
    rw [Metric.eventually_nhds_iff]
    have hNon := trkR1_radiusSet_nonempty (M := M) hM hN X i
    obtain ⟨r0, hr0mem, hyr0⟩ := exists_lt_of_lt_csSup hNon hy'
    obtain ⟨z, h, hhpos, hcount, rfl⟩ := hr0mem
    -- `hcount : M * h ^ 3 < N⁻¹ * card`
    let T : Finset (Fin N) :=
      Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h
    have hTcount : (T.card : ℝ) > M * (N : ℝ) * h ^ 3 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : M * h ^ 3 < (N : ℝ)⁻¹ * (T.card : ℝ) := by
        simpa [T] using hcount
      have hmul : (N : ℝ) * (M * h ^ 3) < (T.card : ℝ) := by
        have := mul_lt_mul_of_pos_left h1 hNpos
        have hcancel : (N : ℝ) * ((N : ℝ)⁻¹ * (T.card : ℝ)) = (T.card : ℝ) := by
          field_simp [hNpos.ne']
        rwa [hcancel] at this
      calc M * (N : ℝ) * h ^ 3 = (N : ℝ) * (M * h ^ 3) := by ring
        _ < (T.card : ℝ) := hmul
    have hTpos : 0 < T.card := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM3 : 0 < M * (N : ℝ) * h ^ 3 := by positivity
      have h : (0 : ℝ) < (T.card : ℝ) := lt_trans hM3 hTcount
      exact_mod_cast h
    have hTne : T.Nonempty := Finset.card_pos.mp hTpos
    obtain ⟨j0, hj0T, hj0min⟩ :=
      Finset.exists_min_image T (fun j : Fin N => h - ‖X j - z‖) hTne
    let ε : ℝ := h - ‖X j0 - z‖
    have hεpos : 0 < ε := by
      dsimp [ε]
      have hlt : ‖X j0 - z‖ < h := by simpa [T] using hj0T
      linarith
    let δ : ℝ := min (ε / 2) (h - ‖X i - z‖ / 4 - y)
    have hδpos : 0 < δ := by
      dsimp [δ]
      have h2 : 0 < h - ‖X i - z‖ / 4 - y := by linarith
      exact lt_min (by positivity) h2
    refine ⟨δ, hδpos, ?_⟩
    intro X' hdist
    rw [dist_pi_lt_iff hδpos] at hdist
    have hcoord : ∀ j : Fin N, ‖X' j - X j‖ < δ := by
      intro j
      have hj := hdist j
      simpa [dist_eq_norm] using hj
    have hTsub : ∀ j ∈ T, ‖X' j - z‖ < h := by
      intro j hj
      have hjT : ‖X j - z‖ < h := by simpa [T] using hj
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      have hmin : ε ≤ h - ‖X j - z‖ := hj0min j hj
      calc ‖X' j - z‖ = ‖(X' j - X j) + (X j - z)‖ := by
            congr 1; abel
        _ ≤ ‖X' j - X j‖ + ‖X j - z‖ := norm_add_le _ _
        _ < δ + ‖X j - z‖ := by linarith [hcoord j]
        _ ≤ ε / 2 + ‖X j - z‖ := by linarith [hδle]
        _ ≤ (h - ‖X j - z‖) / 2 + ‖X j - z‖ := by
            have hnn : 0 ≤ h - ‖X j - z‖ := by linarith
            nlinarith [hmin]
        _ = h - (h - ‖X j - z‖) / 2 := by ring
        _ < h := by linarith
    have hsubT : T ⊆ Finset.univ.filter fun j : Fin N => ‖X' j - z‖ < h := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hTsub j hj
    have hcount' : (T.card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin N => ‖X' j - z‖ < h).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubT
    have hcount'N : M * h ^ 3 < (N : ℝ)⁻¹ *
        ((Finset.univ.filter fun j : Fin N => ‖X' j - z‖ < h).card : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : M * (N : ℝ) * h ^ 3 <
          ((Finset.univ.filter fun j : Fin N => ‖X' j - z‖ < h).card : ℝ) := by
        calc M * (N : ℝ) * h ^ 3 < (T.card : ℝ) := hTcount
          _ ≤ _ := hcount'
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hNpos)
      have hcancel : (N : ℝ)⁻¹ * (M * (N : ℝ) * h ^ 3) =
          ((N : ℝ)⁻¹ * (N : ℝ)) * (M * h ^ 3) := by ring
      rw [hcancel, inv_mul_cancel₀ hNpos.ne', one_mul] at h2
      exact h2
    have hmem' : h - ‖X' i - z‖ / 4 ∈ trkR1_radiusSet M N X' i :=
      ⟨z, h, hhpos, hcount'N, rfl⟩
    have hsup : h - ‖X' i - z‖ / 4 ≤ sSup (trkR1_radiusSet M N X' i) :=
      le_csSup (trkR1_radiusSet_bddAbove hM hN X' i) hmem'
    have hδle2 : δ ≤ h - ‖X i - z‖ / 4 - y := min_le_right _ _
    have hi_lt : ‖X' i - z‖ < ‖X i - z‖ + 4 * (h - ‖X i - z‖ / 4 - y) := by
      have h1 : ‖X' i - z‖ ≤ ‖X i - z‖ + ‖X' i - X i‖ := by
        calc ‖X' i - z‖ = ‖(X i - z) + (X' i - X i)‖ := by congr 1; abel
          _ ≤ ‖X i - z‖ + ‖X' i - X i‖ := norm_add_le _ _
      linarith [hcoord i, hδle2]
    have hy_lt : y < h - ‖X' i - z‖ / 4 := by linarith
    exact lt_of_lt_of_le hy_lt (le_trans hsup (le_max_right _ _))

/-- The stopping radius is Borel measurable in the configuration. -/
lemma trkR3_radius_measurable {M ℓ : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) :
    Measurable fun X : Fin N → Pos => trkR1Radius M ℓ N X i :=
  (trkR3_radius_lsc hM hN i).measurable

/-- `X ↦ trkR1U M ℓ N X` is Borel measurable in the configuration. -/
lemma trkR3_U_measurable {M ℓ : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    Measurable fun X : Fin N → Pos => trkR1U M ℓ N X := by
  have hcont : Continuous fun r : ℝ => (r / ℓ) ^ 6 := by fun_prop
  have hi : ∀ i : Fin N, Measurable fun X : Fin N → Pos =>
      (trkR1Radius M ℓ N X i / ℓ) ^ 6 := by
    intro i
    exact hcont.measurable.comp (trkR3_radius_measurable hM hN i)
  have hsum : Measurable fun X : Fin N → Pos =>
      ∑ i : Fin N, (trkR1Radius M ℓ N X i / ℓ) ^ 6 :=
    Finset.measurable_sum _ (fun i _ => hi i)
  have hmul : Measurable fun X : Fin N → Pos =>
      (N : ℝ)⁻¹ * (∑ i : Fin N, (trkR1Radius M ℓ N X i / ℓ) ^ 6) :=
    measurable_const.mul hsum
  simpa [trkR1U] using hmul

/-- `X ↦ trkR1Lambda ℓ N X i` is Borel measurable in the configuration. -/
lemma trkR3_lambda_measurable {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (i : Fin N) :
    Measurable fun X : Fin N → Pos => trkR1Lambda ℓ N X i := by
  let hker : ℝ → ℝ≥0∞ := fun r =>
    if r < ℓ then (if r = 0 then ⊤ else ENNReal.ofReal ((r ^ 2)⁻¹)) else 0
  have hker_meas : Measurable hker := by
    have hinner : Measurable fun r : ℝ =>
        if r = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((r ^ 2)⁻¹) := by
      have hcont_inv : Measurable fun r : ℝ => ENNReal.ofReal ((r ^ 2)⁻¹) := by
        have h1 : Measurable fun r : ℝ => (r ^ 2)⁻¹ :=
          (measurable_id.pow_const 2).inv
        exact ENNReal.continuous_ofReal.measurable.comp h1
      exact Measurable.ite (measurableSet_singleton 0) measurable_const hcont_inv
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      hinner measurable_const
  have hterm : ∀ j : Fin N, Measurable fun X : Fin N → Pos =>
      (if ‖X i - X j‖ < ℓ then
        if X i = X j then ⊤ else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹) else 0) := by
    intro j
    have hnorm : Measurable fun X : Fin N → Pos => ‖X i - X j‖ :=
      (continuous_norm.comp ((continuous_apply i).sub (continuous_apply j))).measurable
    have hcomp : Measurable fun X : Fin N → Pos => hker ‖X i - X j‖ :=
      hker_meas.comp hnorm
    have hfun_eq : (fun X : Fin N → Pos => hker ‖X i - X j‖) =
        fun X : Fin N → Pos =>
          (if ‖X i - X j‖ < ℓ then
            if X i = X j then ⊤ else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹) else 0) := by
      funext X
      dsimp [hker]
      by_cases hlt : ‖X i - X j‖ < ℓ
      · by_cases heq : X i = X j
        · have hn : ‖X i - X j‖ = 0 := by rw [heq, sub_self, norm_zero]
          simp [hn, heq]
        · have hn : ‖X i - X j‖ ≠ 0 := by
            intro h0
            exact heq (sub_eq_zero.mp (norm_eq_zero.mp h0))
          simp [hlt, heq, hn]
      · simp [hlt]
    rwa [hfun_eq] at hcomp
  have hsum : Measurable fun X : Fin N → Pos =>
      ∑ j ∈ Finset.univ.erase i, (if ‖X i - X j‖ < ℓ then
        if X i = X j then ⊤ else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹) else 0) :=
    Finset.measurable_sum _ (fun j _ => hterm j)
  have hmul : Measurable fun X : Fin N → Pos => (N : ℝ≥0∞)⁻¹ *
      (∑ j ∈ Finset.univ.erase i, (if ‖X i - X j‖ < ℓ then
        if X i = X j then ⊤ else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹) else 0)) :=
    measurable_const.mul hsum
  simpa [trkR1Lambda] using hmul

end VPFPChaos.Tracking.R3
