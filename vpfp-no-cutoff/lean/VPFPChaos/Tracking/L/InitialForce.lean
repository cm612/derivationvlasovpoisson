module

public import VPFPChaos.Tracking.L.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Block L: reduction of the tracking error to the initial force

This file proves the deterministic time-zero reduction used in the lower bound
`eq:track` (TeX lines 807--808): for almost every sample solving the particle
equation and the reference equation, the initial discrepancy between the
empirical force and the reference field is bounded by the tracking supremum
`trackSup 1 T Z γ`.

The continuity of `t ↦ E t (γ t).1` at `0`, which is the only place where the
reference-flow density estimates enter, is kept as an explicit hypothesis
`hcont`; it is not proved here.

Main declarations: `trkL_tendsto_avg_integral`,
`trkL_map_eval_sampleLaw`, `trkL_ae_all_isRef`,
`trkL_trackSup_ge_initialForce`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- `forceC` depends only on the positions of the configuration. -/
lemma trkL_forceC_congr {N : ℕ} {z z' : Config N}
    (h : ∀ i, (z i).1 = (z' i).1) (i : Fin N) :
    forceC N z i = forceC N z' i := by
  unfold forceC
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i, h j]

/-- Along a continuous collision-free path on `[0,T]`, the force `forceC` is
continuous at every time of `[0,T]`. -/
lemma trkL_forceC_continuousWithinAt {N : ℕ} {T : ℝ} {Z : ℝ → Config N}
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) T)
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hno : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (i : Fin N) :
    ContinuousWithinAt (fun s => forceC N (Z s) i) (Icc (0 : ℝ) T) s0 := by
  unfold forceC
  have hcoord : ∀ k : Fin N,
      ContinuousWithinAt (fun s => (Z s k).1) (Icc (0 : ℝ) T) s0 := by
    intro k
    exact ((continuous_fst.comp (continuous_apply k)).comp_continuousOn hZ).continuousWithinAt hs0
  have hterm : ∀ j : Fin N, j ∈ Finset.univ.erase i →
      ContinuousWithinAt (fun s => kC ((Z s i).1 - (Z s j).1)) (Icc (0 : ℝ) T) s0 := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpos : ContinuousWithinAt (fun s => (Z s i).1 - (Z s j).1)
        (Icc (0 : ℝ) T) s0 := by
      have hsub := (hcoord i).sub (hcoord j)
      convert hsub using 1
    have hne : (Z s0 i).1 - (Z s0 j).1 ≠ 0 := sub_ne_zero.mpr (hno s0 hs0 i j hij)
    have hkc : ContinuousAt kC ((Z s0 i).1 - (Z s0 j).1) :=
      trkL_kC_continuousAt (x := (Z s0 i).1 - (Z s0 j).1) hne
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => (Z s i).1 - (Z s j).1) (s := Icc (0 : ℝ) T) (x := s0)
      (g := kC) hkc hpos
  have hsum : ∀ u : Finset (Fin N),
      (∀ j ∈ u, ContinuousWithinAt (fun s => kC ((Z s i).1 - (Z s j).1))
        (Icc (0 : ℝ) T) s0) →
      ContinuousWithinAt (fun s => ∑ j ∈ u, kC ((Z s i).1 - (Z s j).1))
        (Icc (0 : ℝ) T) s0 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        simpa using (continuousWithinAt_const
          (s := Icc (0 : ℝ) T) (x := s0) (b := (0 : Pos)))
    | insert a u ha ih =>
        intro hu
        have h1 := hu a (Finset.mem_insert_self a u)
        have h2 := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
        have h3 : ContinuousWithinAt
            (fun s => kC ((Z s i).1 - (Z s a).1)
              + ∑ j ∈ u, kC ((Z s i).1 - (Z s j).1)) (Icc (0 : ℝ) T) s0 := by
          have hadd := h1.add h2
          convert hadd using 1
        simpa [Finset.sum_insert ha] using h3
  have hsum' := hsum (Finset.univ.erase i) hterm
  have hscaled : ContinuousWithinAt
      (fun s => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        kC ((Z s i).1 - (Z s j).1)) (Icc (0 : ℝ) T) s0 := by
    have hsmul := hsum'.const_smul (N : ℝ)⁻¹
    convert hsmul using 1
  exact hscaled

/-- If `g` has a limit `L` as `t → 0+` and is interval-integrable on `[0,T]`,
then its average over `(0,t)` tends to `L`. -/
lemma trkL_tendsto_avg_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {L : E} {T : ℝ} (hT : 0 < T)
    (hg : IntervalIntegrable g volume 0 T)
    (hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun t : ℝ => (t⁻¹) • ∫ s in (0 : ℝ)..t, g s) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  rcases hlim (ε / 2) (by linarith) with ⟨δ, hδpos, hδ⟩
  refine ⟨min δ T, lt_min hδpos hT, ?_⟩
  intro t htI hdist
  have htpos : 0 < t := htI
  have ht_lt : t < min δ T := by
    simpa [Real.dist_eq, abs_of_pos htpos] using hdist
  have htT : t ≤ T := (le_of_lt ht_lt).trans (min_le_right δ T)
  have htδ : t < δ := lt_of_lt_of_le ht_lt (min_le_left δ T)
  have hgt : IntervalIntegrable g volume 0 t :=
    hg.mono_set (by
      rw [uIcc_of_le htpos.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right htT)
  have hdiff : (t⁻¹) • (∫ s in (0 : ℝ)..t, g s) - L
      = (t⁻¹) • (∫ s in (0 : ℝ)..t, g s - L) := by
    rw [intervalIntegral.integral_sub hgt intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub]
    have hL : (t⁻¹ : ℝ) • ((t - 0) • L) = L := by
      rw [sub_zero, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hL]
  have hbound : ‖∫ s in (0 : ℝ)..t, (g s - L)‖ ≤ (ε / 2) * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := ε / 2) (f := fun s => g s - L) ?_
    · simpa [abs_of_pos htpos] using h
    · intro s hs
      have hs' : s ∈ Set.Ioc (0 : ℝ) t := by
        simpa [Set.uIoc_of_le htpos.le] using hs
      have hsδ : s < δ := lt_of_le_of_lt hs'.2 htδ
      have hsd : dist s 0 < δ := by
        simpa [Real.dist_eq, abs_of_pos hs'.1] using hsδ
      have hmem : s ∈ Set.Ioi (0 : ℝ) := hs'.1
      have hgL := hδ hmem hsd
      have hle : ‖g s - L‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        exact le_of_lt hgL
      exact hle
  have hnorm : ‖(t⁻¹) • (∫ s in (0 : ℝ)..t, g s) - L‖ ≤ ε / 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (g s - L)‖
        ≤ t⁻¹ * ((ε / 2) * t) := by gcongr
      _ = ε / 2 := by field_simp [htpos.ne']
  have hlt : ‖(t⁻¹) • (∫ s in (0 : ℝ)..t, g s) - L‖ < ε := by
    linarith
  simpa [dist_eq_norm] using hlt

/-- The pair of the `i`-th initial point and `i`-th noise has law `oneLaw fIn W`
under `sampleLaw N fIn W`. -/
lemma trkL_map_eval_sampleLaw {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hμ : IsProbabilityMeasure (initialMeasure fIn)) (hW : IsProbabilityMeasure W)
    (i : Fin N) :
    (sampleLaw N fIn W).map (fun ω : Config N × Noise N => (ω.1 i, ω.2 i))
      = oneLaw fIn W := by
  classical
  haveI := hμ
  haveI := hW
  unfold sampleLaw oneLaw
  have h1 : (Measure.pi fun _ : Fin N => initialMeasure fIn).map (Function.eval i)
      = initialMeasure fIn := by
    simpa using (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N => initialMeasure fIn) i).map_eq
  have h2 : (Measure.pi fun _ : Fin N => W).map (Function.eval i) = W := by
    simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin N => W) i).map_eq
  have hf : Measurable (Function.eval i : (Fin N → Phase) → Phase) := measurable_pi_apply i
  have hg : Measurable (Function.eval i : (Fin N → C(ℝ≥0, Pos)) → C(ℝ≥0, Pos)) :=
    measurable_pi_apply i
  have hmap := (MeasureTheory.Measure.map_prod_map
    (μa := Measure.pi fun _ : Fin N => initialMeasure fIn)
    (μc := Measure.pi fun _ : Fin N => W) hf hg).symm
  have hfun : (fun ω : Config N × Noise N => (ω.1 i, ω.2 i))
      = Prod.map (Function.eval i) (Function.eval i) := rfl
  rw [hfun, hmap, h1, h2]

/-- Almost every sample has the reference equation satisfied for all particle
indices simultaneously. -/
lemma trkL_ae_all_isRef {N : ℕ} {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)) := by
  haveI hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  haveI hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  rw [ae_all_iff]
  intro i
  have hmap := trkL_map_eval_sampleLaw (N := N) (fIn := fIn) (W := W) hμ hW i
  have hmeas : Measurable (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact MeasureTheory.ae_of_ae_map (μ := sampleLaw N fIn W) hmeas.aemeasurable
    (by rw [hmap]; exact hdata.solves)

/-- Almost every sample has the field continuity at zero for all particle indices,
assuming the one-particle version under `oneLaw fIn W`. -/
lemma trkL_ae_all_field_cont {N : ℕ} {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (hcont : ∀ᵐ p ∂(oneLaw fIn W),
      Tendsto (fun s => E s (γ p s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (p.1).1))) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      Tendsto (fun s => E s (γ (ω.1 i, ω.2 i) s).1) (𝓝[>] (0 : ℝ))
        (𝓝 (E 0 (ω.1 i).1)) := by
  haveI hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  haveI hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  rw [ae_all_iff]
  intro i
  have hmap := trkL_map_eval_sampleLaw (N := N) (fIn := fIn) (W := W) hμ hW i
  have hmeas : Measurable (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact MeasureTheory.ae_of_ae_map (μ := sampleLaw N fIn W) hmeas.aemeasurable
    (by rw [hmap]; exact hcont)

/-- **Time-zero reduction of the tracking lower bound** (TeX line 807): on the
event where `Z` solves `eq:sde` and the reference equation holds with field
continuity at `0`, the tracking supremum dominates the initial force
discrepancy
`N⁻¹ ∑_i |N⁻¹ ∑_{j≠i} K(X_i(0)-X_j(0)) - E(0,X_i(0))|`. -/
theorem trkL_trackSup_ge_initialForce {N : ℕ} (hN : 1 ≤ N)
    {T C₀ m κ ν : ℝ} (hT : 0 < T) {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (Z : Config N × Noise N → ℝ → Config N)
    (hsol : ∀ᵐ ω ∂(sampleLaw N fIn W), IsSol ν T ω.1 ω.2 (Z ω))
    (hcont : ∀ᵐ p ∂(oneLaw fIn W),
      Tendsto (fun s => E s (γ p s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (p.1).1))) :
    ∀ᵐ ω ∂(sampleLaw N fIn W),
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, ‖forceC N ω.1 i - E 0 (ω.1 i).1‖)
        ≤ trackSup 1 T Z γ ω := by
  classical
  haveI hμProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  haveI hWProb : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  filter_upwards [hsol, trkL_ae_all_isRef hdata, trkL_ae_all_field_cont hdata hcont]
    with ω hsolω hrefω hcontω
  have hZ0 : ∀ i : Fin N, (Z ω 0 i).1 = (ω.1 i).1 := by
    intro i
    have hp := hsolω.position 0 hT0 i
    simpa using hp
  have hγ0 : ∀ i : Fin N, (γ (ω.1 i, ω.2 i) 0).1 = (ω.1 i).1 := by
    intro i
    have hp := (hrefω i).position 0 hT0
    simpa using hp
  have hFint_all : ∀ i : Fin N,
      IntervalIntegrable (fun s => forceC N (Z ω s) i) volume 0 T := by
    intro i
    have hcont_on : ContinuousOn (fun s => forceC N (Z ω s) i) (uIcc (0 : ℝ) T) := by
      rw [uIcc_of_le hT.le]
      intro s hs
      exact trkL_forceC_continuousWithinAt hs hsolω.continuousOn hsolω.noCollision i
    exact hcont_on.intervalIntegrable
  have hmem_nhds : Icc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhdsGT hT)
    intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T] (0 : ℝ) :=
    nhdsWithin_le_iff.mpr hmem_nhds
  have hFcont : ∀ i : Fin N,
      Tendsto (fun s => forceC N (Z ω s) i) (𝓝[>] (0 : ℝ))
        (𝓝 (forceC N (ω.1) i)) := by
    intro i
    have hcw : ContinuousWithinAt (fun s => forceC N (Z ω s) i) (Icc (0 : ℝ) T) 0 :=
      trkL_forceC_continuousWithinAt hT0 hsolω.continuousOn hsolω.noCollision i
    have htend := (hcw.tendsto).mono_left hle_nhds
    have hcongr0 : forceC N (Z ω 0) i = forceC N (ω.1) i :=
      trkL_forceC_congr (N := N) (z := Z ω 0) (z' := ω.1) (fun j => hZ0 j) i
    simpa [hcongr0] using htend
  have hvel : ∀ (i : Fin N) {t : ℝ}, t ∈ Icc (0 : ℝ) T →
      (Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2
        = ∫ s in (0 : ℝ)..t, (forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1) := by
    intro i t ht
    have hvZ := hsolω.velocity t ht i
    have hvγ := (hrefω i).velocity t ht
    have hFint_t : IntervalIntegrable (fun s => forceC N (Z ω s) i) volume 0 t :=
      (hFint_all i).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right ht.2)
    have hEint_t : IntervalIntegrable (fun s => E s (γ (ω.1 i, ω.2 i) s).1) volume 0 t :=
      (hrefω i).integrable.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right ht.2)
    calc (Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2
        = ((ω.1 i).2 + (∫ s in (0 : ℝ)..t, forceC N (Z ω s) i)
              + Real.sqrt (2 * ν) • noiseAt (ω.2 i) t)
          - ((ω.1 i).2 + (∫ s in (0 : ℝ)..t, E s (γ (ω.1 i, ω.2 i) s).1)
              + Real.sqrt (2 * ν) • noiseAt (ω.2 i) t) := by
            rw [hvZ, hvγ]
      _ = (∫ s in (0 : ℝ)..t, forceC N (Z ω s) i)
            - (∫ s in (0 : ℝ)..t, E s (γ (ω.1 i, ω.2 i) s).1) := by abel
      _ = ∫ s in (0 : ℝ)..t,
            (forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1) :=
          (intervalIntegral.integral_sub hFint_t hEint_t).symm
  have hlim_i : ∀ i : Fin N,
      Tendsto (fun t : ℝ => ‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖ / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖forceC N (ω.1) i - E 0 (ω.1 i).1‖) := by
    intro i
    have hE0 : E 0 (ω.1 i).1 = E 0 ((γ (ω.1 i, ω.2 i) 0).1) := by rw [hγ0 i]
    have hE2 : Tendsto (fun s => E s (γ (ω.1 i, ω.2 i) s).1)
        (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (ω.1 i).1)) := by
      simpa [hE0] using hcontω i
    have hgcont : Tendsto
        (fun s => forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1)
        (𝓝[>] (0 : ℝ))
        (𝓝 (forceC N (ω.1) i - E 0 (ω.1 i).1)) :=
      (hFcont i).sub hE2
    have hgint : IntervalIntegrable
        (fun s => forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1) volume 0 T :=
      (hFint_all i).sub (hrefω i).integrable
    have havg := trkL_tendsto_avg_integral (T := T) (L := forceC N (ω.1) i - E 0 (ω.1 i).1)
      hT hgint hgcont
    have hnorm := (tendsto_norm (x := forceC N (ω.1) i - E 0 (ω.1 i).1)).comp havg
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖(t⁻¹) • ∫ s in (0 : ℝ)..t, (forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1)‖
          = ‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖ / t := by
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      have htpos : 0 < t := ht.1
      have hEq := hvel i ⟨ht.1.le, ht.2.le⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), hEq]
      field_simp [htpos.ne']
    exact hnorm.congr' hevent
  let fi : Fin N → ℝ → ℝ := fun i t =>
    ‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖ / t
  let ai : Fin N → ℝ := fun i => ‖forceC N (ω.1) i - E 0 (ω.1 i).1‖
  have hsum_tendsto : Tendsto (fun t : ℝ => ∑ i : Fin N, fi i t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin N, ai i)) := by
    have hfin : ∀ s : Finset (Fin N),
        Tendsto (fun t : ℝ => ∑ i ∈ s, fi i t) (𝓝[>] (0 : ℝ))
          (𝓝 (∑ i ∈ s, ai i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
      | insert a s ha ih =>
          have h1 : Tendsto (fi a) (𝓝[>] (0 : ℝ)) (𝓝 (ai a)) := hlim_i a
          have h2 := h1.add ih
          simpa [Finset.sum_insert ha] using h2
    simpa using hfin Finset.univ
  have hreal_tendsto : Tendsto (fun t : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, fi i t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((N : ℝ)⁻¹ * ∑ i : Fin N, ai i)) :=
    hsum_tendsto.const_mul ((N : ℝ)⁻¹)
  have hENN_tendsto : Tendsto
      (fun t : ℝ => ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, fi i t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ai i))) :=
    ENNReal.tendsto_ofReal hreal_tendsto
  have hq_ge : ∀ t ∈ Ioc (0 : ℝ) T,
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, fi i t)
        ≤ avgNorm 1 (fun i => dev Z γ ω i t) / ENNReal.ofReal t := by
    intro t ht
    have htpos : 0 < t := ht.1
    have hleft : (ENNReal.ofReal ((N : ℝ)⁻¹) *
          ∑ i : Fin N, ENNReal.ofReal (‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖))
        / ENNReal.ofReal t
        = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, fi i t) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_div_of_pos htpos]
      congr 1
      simp only [fi]
      rw [mul_div_assoc, Finset.sum_div]
    have hmajor : ENNReal.ofReal ((N : ℝ)⁻¹) *
          ∑ i : Fin N, ENNReal.ofReal (‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖)
        ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, dev Z γ ω i t := by
      rw [hNinv]
      gcongr with i
      unfold dev dPhase
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖
          ≤ ‖(Z ω t i).1 - (γ (ω.1 i, ω.2 i) t).1‖
            + ‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖ := by
        linarith [norm_nonneg ((Z ω t i).1 - (γ (ω.1 i, ω.2 i) t).1)]
      exact h1
    have hdiv := ENNReal.div_le_div_right hmajor (ENNReal.ofReal t)
    calc ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, fi i t)
        = (ENNReal.ofReal ((N : ℝ)⁻¹) *
            ∑ i : Fin N, ENNReal.ofReal (‖(Z ω t i).2 - (γ (ω.1 i, ω.2 i) t).2‖))
            / ENNReal.ofReal t := hleft.symm
      _ ≤ ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, dev Z γ ω i t) / ENNReal.ofReal t := hdiv
      _ = avgNorm 1 (fun i => dev Z γ ω i t) / ENNReal.ofReal t := by
          rw [trkL_avgNorm_one]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, fi i t) ≤ trackSup 1 T Z γ ω := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have htmem : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    exact (hq_ge t htmem).trans (trkL_lt_trackSup ht.1 ht.2.le)
  exact le_of_tendsto hENN_tendsto hev

end VPFPChaos.Tracking
