import RepulsiveChaos.Long.Endgame

/-!
# Blueprint statements for `Long/Groups.lean`, `Long/Affine.lean`, `Long/Endgame.lean` and `long_discard_budget`

Statements only (`sorry` proofs); proofs, sizes, truth check and the order of coding are in `harness/blueprint/LONG-PROOFS.md`.
`long_chord_lower` (haikuC31, `LONG-CHORD.md`), `long_or_fast`, `observation_incidence` and `observation_normalization` are not here.
The file imports the library, so every definition is the library one.  A statement named `*_assembly` has the shape of a library theorem
(proved from the pieces in the md); the other lemmas are new.  Results that are still `sorry` in the library and are used by the proofs:
`stress_action_bound`, `stress_chord_bound`, `stress_line_fast`, `marked_metric_bound`, `fast_passage_bound`, `convex_gap_metric`, `softmax_test_facts`,
`retained_card_le`, `excursion_cost_le`, `frame_weight_sum` (FastProofs).

Quantifier convention: every `∃ C A N₀` precedes all trajectory data (`n d p a full P H s rho fam tests ...`).
`LongData` is a blueprint abbreviation for the hypotheses repeated in all long theorems.
-/

namespace RepulsiveChaos.LongProofs

open MeasureTheory Set
open Classical
open scoped ENNReal


/-! ## Part DL/CH. `direction_law_facts` and `direction_chain_bound` -/

section PartCH
variable {n : ℕ}

/-- (DL1) The direction map is a.e. measurable for any measure carried by the prefix `[0,Hs] × Fin n`: `a.x`, `a.v` are only
continuous on `[0,T]`, so one restricts to the measurable set `S = Icc 0 (H s) ×ˢ univ`
(`ContinuousOn.aemeasurable`, `AEMeasurable.mono_set`-style, `Measure.restrict` of a null complement). -/
theorem scaledN_aemeasurable (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (μ : Measure (ℝ × Fin n))
    (hμ : μ (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))ᶜ = 0) :
    AEMeasurable (fun z : ℝ × Fin n => scaledN a H z.1 i z.2) μ := by
  sorry

/-- (DL2) Unit length a.e.: on `{z.1 ∈ [0,Hs], z.2 ≠ i}` the relative radius is positive (`StressData.distinct`). -/
theorem scaledN_norm_ae (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (μ : Measure (ℝ × Fin n))
    (hμ : μ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H * s) ∧ z.2 ≠ i}ᶜ = 0) :
    ∀ᵐ z ∂μ, ‖scaledN a H z.1 i z.2‖ = 1 := by
  sorry

/-- (DL3) Assembly of `direction_law_facts`: `Measure.map` of a probability measure by an a.e. measurable map is a probability measure
(`Measure.isProbabilityMeasure_map`), and `ae_map_iff`. -/
theorem direction_law_facts_assembly {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) (ha : StressData p a) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T)
    (hprob : IsProbabilityMeasure (normalizedObservation p a H s t c i))
    (hsupp : normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0) :
    IsProbabilityMeasure (directionLaw p a H s t c i) ∧
    (∀ᵐ v ∂directionLaw p a H s t c i, ‖v‖=1) := by
  sorry

/-- (CH1) For unit vectors `crossNorm v w = sineAngle v w` (`‖v‖ = ‖w‖ = 1`, `Real.sqrt` of the same radicand). -/
theorem crossNorm_eq_sine (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : crossNorm v w = sineAngle v w := by
  sorry

/-- (CH2) Triangle inequality of the rank-one projection metric: by `rankOne_sine` the quantity `sineAngle v w` is the operator norm
of `v⊗v - w⊗w` (first part gives `≤`, the attained `u` of the second part gives `≥`), and the operator norm is a norm. -/
theorem crossNorm_triangle (u v w : Pos) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    crossNorm u w ≤ crossNorm u v + crossNorm v w := by
  sorry

/-- (CH3) Measure-valued chain: for probability measures `ν 0, …, ν (m+1)` on unit vectors with `m ≥ 0`,
`∫∫ crossNorm ∂ν(m+1) ∂ν 0 ≤ ∑_{r ≤ m} ∫∫ crossNorm ∂ν(r+1) ∂ν r` (the integral over the later law is the inner one, as in `angleCost`).
Induction on `m`; `∫_x∫_z c ≤ ∫_x∫_y∫_z (c(x,y) + c(y,z))` by `CH2` and `ν y` probability, `integral_integral_swap` (bounded measurable
integrand `crossNorm ≤ 1` a.e. on unit vectors; `crossNorm` continuous). -/
theorem crossNorm_measure_chain (m : ℕ) (ν : ℕ → Measure Pos) (hprob : ∀ r ≤ m + 1, IsProbabilityMeasure (ν r))
    (hunit : ∀ r ≤ m + 1, ∀ᵐ v ∂ν r, ‖v‖ = 1) :
    (∫ x, ∫ y, crossNorm x y ∂ν (m + 1) ∂ν 0) ≤
      ∑ r ∈ Finset.range (m + 1), ∫ x, ∫ y, crossNorm x y ∂ν (r + 1) ∂ν r := by
  sorry

/-- (CH4) Reading the family: for `(i,j,e)` with `i<j`, retained, long, clean, the centres of this passage are `q 0, …, q (m-1)` (`m ≥ 2`, injective)
and the laws telescope: there is `ν : ℕ → Measure Pos` with `ν 0 = dirac n(e.1)`, `ν m = dirac n(e.2)`, `incomingLaw (q r) = ν r`,
`outgoingLaw (q r) = ν (r+1)` for `r < m`, and `ν r = directionLaw` at the time of `q (r-1)` for `0 < r < m` (unfold `incomingLaw`, `outgoingLaw`,
`CentreFamily.Valid`: `previous = some t_{r-1}`, `time = e.2` exactly for the last). -/
theorem chain_laws_of_family (p : StressParams) (a : StressPaths n) (H s rho c : ℝ) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e) (hc : cleanLong p a H s i j e) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ q : Fin m → Fin fam.count, Function.Injective q ∧
      (∀ x, samePassage (fam.centre x) i j e ↔ ∃ r, q r = x) ∧
      ∃ ν : ℕ → Measure Pos,
        ν 0 = Measure.dirac (scaledN a H e.1 i j) ∧ ν m = Measure.dirac (scaledN a H e.2 i j) ∧
        (∀ r : Fin m, incomingLaw p a H s c (fam.centre (q r)) = ν r ∧
          outgoingLaw p a H s c (fam.centre (q r)) = ν (r + 1)) ∧
        (∀ r : Fin m, 0 < r.val → ν r.val = directionLaw p a H s (fam.centre (q ⟨r.val - 1, by omega⟩)).time c i) := by
  sorry

/-- (CH5) Assembly of `direction_chain_bound`: `CH4`, `direction_law_facts_assembly` for each `ν r` (`hprob` is given at every centre time,
predecessor times included), `CH3`, `Finset.sum_image` for the injective `q`, and `excursionDirection = crossNorm (n e.1) (n e.2) = ∫∫` against the two Diracs. -/
theorem direction_chain_bound_assembly {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hprob : ∀ q, IsProbabilityMeasure (normalizedObservation p a H s
      (fam.centre q).time c (fam.centre q).anchor) ∧
      normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
        (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ=0)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e)
    (hc : cleanLong p a H s i j e) :
    excursionDirection a H i j e ≤
      ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        angleCost p a H s c (fam.centre q) := by
  sorry

end PartCH

/-! ## Part FC. `finite_centre_chains` -/

section PartFC
variable {n : ℕ}

/-- (FC1) The set of triples `(i,j,e)`, `i<j`, retained, long and clean at a level is finite (`retained_card_le` of `FastProofs.lean`, finite union over pairs). -/
theorem passages_finite (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s rho : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) :
    {x : Fin n × Fin n × (ℝ × ℝ) | x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2}.Finite := by
  sorry

/-- (FC2) Abstract chain: with `h ≥ h₀ > 0` and `a < b` the iteration `t_{k+1} = min b (t_k + h(t_k)/64)` from `a` reaches `b`
after finitely many steps (`t_k ≥ min b (a + k h₀/64)`, then `Nat.find` of the first `k` with `t_k = b`), strictly increasing until then, `m ≥ 2`. -/
theorem chain_exists (a b h₀ : ℝ) (h : ℝ → ℝ) (hab : a < b) (h0 : 0 < h₀) (hh : ∀ t, h₀ ≤ h t) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ t : ℕ → ℝ, t 0 = a ∧ t (m - 1) = b ∧
      ∀ r, r + 1 < m → t (r + 1) = min b (t r + h (t r) / 64) ∧ t r < t (r + 1) := by
  sorry

/-- (FC3) Plumbing: given for every admissible triple a chain (`m`, times) obeying the recursion, the sigma-type of all
centres is finite, enumerated by `Finset.equivFin`; injectivity from `(anchor, companion, passage, time)`; `previous` recorded;
`CentreFamily.Valid` unfolds to the hypotheses.  RISK (dependent types), split: enumeration 80, validity 90. -/
theorem centreFamily_of_chains (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (S : Finset (Fin n × Fin n × (ℝ × ℝ)))
    (hS : ∀ x, x ∈ S ↔ (x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2))
    (chain : Fin n × Fin n × (ℝ × ℝ) → ℕ × (ℕ → ℝ))
    (hchain : ∀ x ∈ S, 2 ≤ (chain x).1 ∧ (chain x).2 0 = x.2.2.1 ∧ (chain x).2 ((chain x).1 - 1) = x.2.2.2 ∧
      ∀ r, r + 1 < (chain x).1 →
        (chain x).2 (r + 1) = min x.2.2.2 ((chain x).2 r + tentHeight p a H s ((chain x).2 r) x.1 / 64) ∧
        (chain x).2 r < (chain x).2 (r + 1)) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  sorry

/-- (FC4) Assembly of `finite_centre_chains`: `FC1`, `FC2` with `h = tentHeight · i` and `h₀ = sqrt(η/(k ell)) > 0`
(`tent_height_facts`, `tentEta_pos`, `ell_pos`; `k ≥ 1`), `Classical.choose` for the chains, `FC3`. -/
theorem finite_centre_chains_assembly {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  sorry

end PartFC

/-! ## Part G. `group_midpoint_facts`, `group_tent_facts`, `group_observer_bound` -/

/-- Common hypotheses of the long theorems, after the constants (blueprint abbreviation only; unfold it in the proofs). -/
def LongData {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a) (H s rho : ℝ) : Prop :=
  StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧ rho ∈ Icc (1/2:ℝ) 1 ∧
    negativeTentBudget p a full H s rho

section PartG
variable {n : ℕ}

/-- (GM1a) Residence side: a passage of duration `≥ θ h` with `h ≥ U` and `t ∈ [e1,e2]` contains a side of `t` of length `≥ θ U/2`.
Pure real: `inc_height_ge_unit`, `inc_longPassage_len`; one of `t - e1`, `e2 - t` is `≥ (e2-e1)/2`. -/
theorem residence_side {e1 e2 t U h : ℝ} (hU : 0 < U) (hUh : U ≤ h) (ht : t ∈ Icc e1 e2)
    (hdur : longTheta * h ≤ e2 - e1) :
    longTheta * U / 2 ≤ t - e1 ∨ longTheta * U / 2 ≤ e2 - t := by
  sorry

/-- (GM1b) Mean value for a `C²` vector function: if `‖f β - f α‖ ≤ 2` then `‖f' u‖ ≤ 2/(β-α) + ∫_α^β ‖f''‖` for `u ∈ [α,β]`.
Used with `f = relX` scaled (so `‖f‖ = r ≤ 1`), `f' = W`, `f'' = ` relative acceleration. -/
theorem derivative_mean_bound {α β : ℝ} (hαβ : α < β) (f : ℝ → Pos) (hf : ContDiffOn ℝ 2 f (Icc α β))
    (h2 : ‖f β - f α‖ ≤ 2) {u : ℝ} (hu : u ∈ Icc α β) :
    ‖derivWithin f (Icc α β) u‖ ≤ 2 / (β - α) +
      ∫ x in Icc α β, ‖derivWithin (derivWithin f (Icc α β)) (Icc α β) x‖ := by
  sorry

/-- (GM1c) Continuity bootstrap: `g` continuous on `[t0, t1]`, `g t0 ≤ C0`, and `g ≤ R0` on `[t0,u]` implies `g u ≤ C0 + 1`; with `C0 + 1 < R0`
the bound `g ≤ C0 + 1` holds on all of `[t0,t1]`.  (First-exit argument.)  The mirror image on `[t1,t0]` is the same lemma applied to `g (-·)`. -/
theorem continuity_bootstrap {t0 t1 C0 R0 : ℝ} (g : ℝ → ℝ) (hg : ContinuousOn g (Icc t0 t1)) (h0 : g t0 ≤ C0)
    (hR : C0 + 1 < R0) (hstep : ∀ u ∈ Icc t0 t1, (∀ x ∈ Icc t0 u, g x ≤ R0) → g u ≤ C0 + 1) :
    ∀ u ∈ Icc t0 t1, g u ≤ C0 + 1 := by
  sorry

/-- (GM1d) Relative position and velocity at a centre and in a window of width `θU/128` around it (`U` the dyadic unit of the tent height).
Residence (`GM1a`, `inc_longPassage_len`), mean velocity (`GM1b`, `r ≤ 1` on `e`), `full_relative_force` with `R = 1` (acceleration `≤ C ell M_full`, `tent ≥ U/2`
on the residence side, so integral `≤ 2C δ0/U`), then `GM1c` with `R0 = 4` for the window (acceleration integral `≤ C_{R0} δ0/U` while `r ≤ R0`).
Uses `negativeTentBudget` (`negativeLimit = L⁻¹`) for the force; `cleanLong` only for the window `⊆ [0,Hs]`. -/
theorem relative_bounds_at_centre (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
    cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      let U := heightUnit (heightIndex (tentHeight p a H s t i))
      ∀ t' ∈ Icc (t - longTheta * U / 128) (t + longTheta * U / 128),
        scaledR a H t' i j + U * ‖scaledW a H t' i j‖ ≤ C := by
  sorry

/-- (GM2) Points with the same unit-cube index are within `√3`. -/
theorem cube_diam {x y : Pos} (h : cubeIndex 1 0 x = cubeIndex 1 0 y) : ‖x - y‖ ≤ Real.sqrt 3 := by
  sorry

/-- (GM3) Counting cubes: the cube indices of points within `C` of a fixed `x` number at most `(2 ⌈C⌉ + 3)^3`. -/
theorem cube_count (x : Pos) (C : ℝ) (hC : 0 ≤ C) :
    {k : Frame | ∃ y : Pos, cubeIndex 1 0 y = k ∧ ‖y - x‖ ≤ C}.ncard ≤ (2 * ⌈C⌉₊ + 3) ^ 3 := by
  sorry

/-- (GM4) Three pairwise interior-disjoint intervals, each of length `≥ ℓ`, cannot all meet an interval of length `< ℓ`
(the middle one would be contained in it).  Used for "at most two passages of a pair per cell". -/
theorem three_intervals_impossible {ℓ : ℝ} (hℓ : 0 < ℓ) {c d : ℝ} (hcd : d - c < ℓ) (e : Fin 3 → ℝ × ℝ)
    (hlen : ∀ r, ℓ ≤ (e r).2 - (e r).1) (hmeet : ∀ r, ((Icc (e r).1 (e r).2) ∩ Icc c d).Nonempty)
    (hdisj : ∀ r r', r ≠ r' → Disjoint (Ioo (e r).1 (e r).2) (Ioo (e r').1 (e r').2)) : False := by
  sorry

/-- (GM5) At most two centres of one passage in one key: three centres of a passage with the same scale and cell have times in an interval of
length `< U/64` (cell length), while all steps of the chain except the last are `≥ U/64` (`min b (t + h/64)`, `h ≥ U`); the middle of three is not last. -/
theorem at_most_two_centres_per_key {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (i j : Fin n) (e : ℝ × ℝ)
    (q1 q2 q3 : Fin fam.count) (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hs1 : samePassage (fam.centre q1) i j e) (hs2 : samePassage (fam.centre q2) i j e)
    (hs3 : samePassage (fam.centre q3) i j e)
    (hk12 : centreKey p a H s (fam.centre q1) = centreKey p a H s (fam.centre q2))
    (hk13 : centreKey p a H s (fam.centre q1) = centreKey p a H s (fam.centre q3)) : False := by
  sorry

/-- (GM6) Same unordered pair, same key: at most two passages (`GM4`; excursions of one pair at one level are interior-disjoint,
`excursions_enumerable`/`DeepExcursion`), so at most `2 × 2 = 4` centres per pair of labels in a group. -/
theorem at_most_four_centres_per_pair {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) (hL : LongData p a full H s rho) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (K : GroupKey) (i j : Fin n) (hij : i < j) :
    ((groupCentres p a H s fam K).filter (fun q =>
      (fam.centre q).anchor = i ∧ (fam.centre q).companion = j)).card ≤ 4 := by
  sorry

/-- (GM7) Assembly, diameter clause of `group_midpoint_facts`: `relative_bounds_at_centre` (anchor-companion, `t` within `θU/128` of the cell midpoint `t_*`:
`inc_cell_close`), same-key anchors in one unit cube (`cube_diam`, applied to `x` and `U·V`) and the triangle inequality. -/
theorem group_diameter_assembly (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      labels.Nonempty ∧ ∀ i ∈ labels, ∀ j ∈ labels, scaledR a H t i j + U * ‖scaledW a H t i j‖ ≤ C := by
  sorry

/-- (GM8) Assembly, overlap clause: a label `i` in a group of `(jScale,cCell)` has its marks `(x_i(t_*), U V_i(t_*))` within `C` of the
group's cubes (`GM7`, `cube_diam`); the marks of `i` depend only on `(jScale,cCell)`, so the cubes are among `≤ (cube_count)²` pairs; a key is
determined by its cubes at fixed scale and cell. -/
theorem group_overlap_assembly (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ jScale cCell (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale = jScale ∧ K.cell = cCell ∧ i ∈ groupLabels p a H s fam K)).card : ℝ) ≤ C := by
  sorry

/-- (GM9) Assembly, incidence clause: split the centres incident to `i` by the other label (`GM6`), `≤ 4` each, `≤ labels.card - 1` other labels
(a centre with anchor `i` has companion in `labels`; orientation `anchor < companion` makes the two kinds disjoint). -/
theorem group_incidence_assembly {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) (hL : LongData p a full H s rho) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (K : GroupKey) (i : Fin n) (hi : i ∈ groupLabels p a H s fam K) :
    ((groupCentres p a H s fam K).filter (fun q =>
      (fam.centre q).anchor = i ∨ (fam.centre q).companion = i)).card ≤ 4 * (groupLabels p a H s fam K).card := by
  sorry

/-! ### `group_tent_facts` -/

/-- (GT1) Height ratio along a step: `f` 1-Lipschitz, `0 ≤ t' - t ≤ f t / 64` gives `63 f t/64 ≤ f t' ≤ 65 f t/64`. -/
theorem lip_height_ratio {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {t t' : ℝ} (hf0 : 0 ≤ f t) (ht : t ≤ t')
    (hstep : t' - t ≤ f t / 64) : 63 * f t / 64 ≤ f t' ∧ f t' ≤ 65 * f t / 64 := by
  sorry

/-- (GT2) The recorded predecessor satisfies the chain recursion: `time - t ∈ [0, h(t)/64]` (unfold `CentreFamily.Valid`; `time = min q (t + h/64)`). -/
theorem centre_step_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (q : Fin fam.count) (t : ℝ)
    (ht : (fam.centre q).previous = some t) :
    0 ≤ (fam.centre q).time - t ∧
      (fam.centre q).time - t ≤ tentHeight p a H s t (fam.centre q).anchor / 64 := by
  sorry

/-- (GT3) A finite union of closed intervals, each containing a fixed nonempty `[A,B]`, is `[inf, sup]`. -/
theorem union_Icc_eq {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (c r : ι → ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hr : ∀ k ∈ S, 0 ≤ r k) (hA : ∀ k ∈ S, c k - r k ≤ A) (hB : ∀ k ∈ S, B ≤ c k + r k) :
    (⋃ k ∈ S, Icc (c k - r k) (c k + r k)) =
      Icc (S.inf' hS (fun k => c k - r k)) (S.sup' hS (fun k => c k + r k)) := by
  sorry

/-- (GT4) Geometry of a group base: for every tent point `(i,s)` of the group, `|s - t_*| ≤ 2U/63 + θU/128` and `h(s)` lies in `[U·63/65, 2U·65/63]`-type ranges
(`GT1`, `GT2`, `inc_cell_close`, `lip` of the height), so the base of the tent contains `[t_*-3U/4, t_*+3U/4]` and lies in `[t_*-3U, t_*+3U]`; `GT3` gives
`base = Icc lo hi`; the prefix inclusion is the first clause of `cleanLong` (expanded cell `⊆ [0,Hs]`, `E ⊇ [t_*-3U,t_*+3U]`).  Conjuncts 1-4 of `group_tent_facts`. -/
theorem group_base_geometry (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let base := groupBase p a H s fam K
      base = Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
      Icc (t - 3 * U / 4) (t + 3 * U / 4) ⊆ base ∧ base ⊆ Icc (t - 3 * U) (t + 3 * U) ∧
      base ⊆ Icc 0 (H * s) := by
  sorry

/-- (GT5) `U ≥ ½ √(η/(k ell)) ≥ 4 (log 2N)²` for `N ≥ N₀` (`tent_height_facts`, `k ell ≤ λ k ≤ N^{-Δ}`, `η = L^{-8}`),
so `[t_*-U/2, t_*+U/2] ⊆ groupInterior` (from `group_base_geometry`). -/
theorem group_inner_contains (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      Icc (t - U / 2) (t + U / 2) ⊆ groupInterior p a H s fam K := by
  sorry

/-- (GT6) The geometric inequality of the extreme tent: `a ≤ t_* - 3U/4`, `b ≤ t_* + 3U`, `t_* ≤ s ≤ u ≤ b_G`, `a_G ≤ a`, `b = b_G`:
`|s-u| + min(u - a_G, b_G - u) ≤ 4 min(s - a, b - s)`.  (Mirror for `u ≤ s ≤ t_*` by reflection.) -/
theorem depth_geometry {aG bG a b ts u s U : ℝ} (hU : 0 < U) (ha : a ≤ ts - 3 * U / 4) (hb : b ≤ ts + 3 * U)
    (hbG : b = bG) (haG : aG ≤ a) (hs : ts ≤ s) (hsu : s ≤ u) (hub : u ≤ bG) (hab : a ≤ s) (hsb : s ≤ b) :
    |s - u| + min (u - aG) (bG - u) ≤ 4 * min (s - a) (b - s) := by
  sorry

/-- (GT7) Comparison of local counts: if `r_ij ≤ C0` at time `τ` then `localCountM j ≤ (1+C0)^3 (localCountM i + 1)`
(`1 + r_jl ≤ (1+C0)(1 + r_il)`, and the term `l = i` of `M_j` is `(1+r_ij)^{-3} ≤ 1`). -/
theorem localCount_comparison {n : ℕ} (a : StressPaths n) (H τ C0 : ℝ) (hC0 : 0 ≤ C0) (i j : Fin n)
    (hij : scaledR a H τ i j ≤ C0) :
    localCountM a H τ j ≤ (1 + C0) ^ 3 * (localCountM a H τ i + 1) := by
  sorry

/-- (GT8) Pairwise comparability on the whole base (6th conjunct of `group_tent_facts`): bootstrap (`GM1c`) from `t_*`
(`group_diameter_assembly`), `full_relative_force` with `R0`, double integration with `depth_geometry`; the anchor of the extreme tent is among the labels
(same anchor for predecessor).  The accelerations are weighted by the full count of the extreme tent's anchor and `negativeTentBudget` is applied to
the extreme tent (which lies in a passage of the family). -/
theorem group_pair_comparison (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ i ∈ groupLabels p a H s fam K, ∀ j ∈ groupLabels p a H s fam K, ∀ u ∈ groupBase p a H s fam K,
        scaledR a H u i j + groupDepth p a H s fam K u * ‖scaledW a H u i j‖ ≤ C := by
  sorry

/-- (GT9) Group mass bounds (7th and 8th conjunct): `1 + M_j ≤ C (1 + M_{anchor of extreme tent})` by `GT7`, `GT8`; tent budget of each extreme
(`ell ∫ tent M ≤ η` from `tent_height_facts`, `ell U² ≤ η`), `d_G ≤ 4 d_t` (`GT6`); `ell ∫ d_G ≤ C ell U² ≤ Cη`; and `ell U² |labels| ≤ Cη`
since `1 + M_j ≥ c |labels|` on `[t_*-U/2,t_*+U/2]` (all labels within `C` of `j`, each term `≥ (1+C)^{-3}`). -/
theorem group_mass_bounds (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let labels := groupLabels p a H s fam K
      (∀ i ∈ labels, ell p H * (∫ u in groupBase p a H s fam K,
        groupDepth p a H s fam K u * (1 + localCountM a H u i)) ≤ C * tentEta p) ∧
      ell p H * U ^ 2 * labels.card ≤ C * tentEta p := by
  sorry

/-- (GT10) Cauchy-Schwarz with a weight: `∫_I √(k M) ≤ √k (∫ d M)^{1/2} (∫_I d⁻¹)^{1/2}` on a set where `d > 0`. -/
theorem weighted_cs {I : Set ℝ} (hI : MeasurableSet I) (d M : ℝ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hd : ∀ u ∈ I, 0 < d u) (hM : ∀ u ∈ I, 0 ≤ M u) (hint : IntegrableOn (fun u => d u * M u) I)
    (hint' : IntegrableOn (fun u => (d u)⁻¹) I) :
    (∫ u in I, Real.sqrt (k * M u)) ≤
      Real.sqrt k * Real.sqrt (∫ u in I, d u * M u) * Real.sqrt (∫ u in I, (d u)⁻¹) := by
  sorry

/-- (GT11) Logarithmic integral: for `L2 > 0`, `lo + L2 ≤ hi - L2`: `∫_{lo+L2}^{hi-L2} (min(u-lo, hi-u))⁻¹ ≤ 2 (log((hi-lo)/L2) + 1)`. -/
theorem inverse_depth_integral {lo hi L2 : ℝ} (hL : 0 < L2) (hlen : lo + L2 ≤ hi - L2) :
    (∫ u in Icc (lo + L2) (hi - L2), (min (u - lo) (hi - u))⁻¹) ≤ 2 * (Real.log ((hi - lo) / L2) + 1) := by
  sorry

/-- (GT12) Velocity variation (9th conjunct): anchor `i`: exterior impulse `≤ L⁻¹` (`cleanLong` 3rd clause on the expanded cell containing the base),
internal force `≤ C ell √(k M_i)` (Cauchy-Schwarz of the row, `F_H ≤ C ell (1+r)^{-2}`), `GT10`, `GT11`, `GT9`, `η = L^{-8}`, `log U ≤ C_D L`:
variation `≤ C √(k ell η L)·L → 0`; other labels `j`: `‖V_j - V_i‖ ≤ C L^{-2}` from `group_pair_comparison` at depth `≥ L²`. -/
theorem group_velocity_variation (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ i ∈ groupLabels p a H s fam K, ∀ u ∈ groupInterior p a H s fam K,
        ‖scaledV a H u i - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i‖ ≤ C := by
  sorry

/-! ### `group_observer_bound` -/

/-- (GO1) The marked weight dominates the observed density factor: if `i = l` it is `ell ≥ ell (1+0)^{-3}`; if `i ≠ l`, `‖W_il‖ ≤ 3`, `r > 0`:
`ell (1 + r)^{-3} ≤ scaledForce / r` (inner core `r^{-σ} ≥ 1` for `r ≤ 1`, outer `r^{-3}`; `dimForce`, `scaledForce`). -/
theorem markedWeight_ge {n : ℕ} (p : StressParams) (a : StressPaths n) (hσ : 0 < p.sigma) (hσ' : p.sigma < 1/2) (hlam : 0 ≤ p.lam)
    (H τ : ℝ) (i l : Fin n) (hW : ‖scaledW a H τ i l‖ ≤ 3) (hr : i ≠ l → 0 < scaledR a H τ i l) :
    ell p H * (1 + scaledR a H τ i l) ^ (-3 : ℝ) ≤ markedWeight p a H τ i l := by
  sorry

/-- (GO2) Support: if `(u,l)` lies in the filter of the tent at `z`, then `tent_z(u) ≥ L²` and `u ∈ [0,Hs]`; the base of that tent lies in `groupBase`
(`group_base_geometry`, `GT2`) so `u ∈ groupInterior`. -/
theorem observer_support_interior (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ z ∈ groupTentPoints p a H s fam K,
        observationFilter p a H s z.2 c z.1 ⊆ groupInterior p a H s fam K ×ˢ univ := by
  sorry

/-- (GO3) Pointwise density bound on the filter: for `z` a tent point of the group, `i` a label, `(u,l)` in the filter with `u` interior:
`ell/η · tent · (1+r_{z.1,l})^{-3} ≤ C U/η · markedWeight u i l`.  `tent ≤ h ≤ C U`, `1 + r_{z.1,l} ≥ c (1 + r_{il})` (`group_pair_comparison`),
`‖W_il‖ ≤ 3` (filter: `‖W_{z.1,l}‖ ≤ 1`, `‖V_i - V_{z.1}‖ ≤ C L^{-2}`), `markedWeight_ge`. -/
theorem observer_density_pointwise (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ z ∈ groupTentPoints p a H s fam K, ∀ i ∈ groupLabels p a H s fam K,
        ∀ y ∈ observationFilter p a H s z.2 c z.1, y.1 ∈ groupInterior p a H s fam K →
          ell p H / tentEta p * tent z.2 (tentHeight p a H s z.2 z.1) y.1 *
              (1 + scaledR a H y.1 z.1 y.2) ^ (-3 : ℝ) ≤
            C * heightUnit K.scale / tentEta p * markedWeight p a H y.1 i y.2 := by
  sorry

/-- (GO4) Measure domination from a pointwise bound, general form: `m = c⁻¹ • (μ.restrict F).withDensity g`, `F ⊆ S`, `c0 ≤ c`, `g ≤ c0 f` on `F`
imply `m ≤ (μ.restrict S).withDensity f` (`Measure.le_iff`, `withDensity_apply`, `lintegral_mono`).  Apply with `c = normalizing mass ≥ 5κ`. -/
theorem withDensity_dominated {α : Type*} [MeasurableSpace α] (μ : Measure α) {F S : Set α} (hF : MeasurableSet F)
    (hS : MeasurableSet S) (hFS : F ⊆ S) (g f : α → ℝ≥0∞) {c0 : ℝ≥0∞}
    (hc0 : c0 ≠ 0) (hc0' : c0 ≠ ⊤) (hgf : ∀ x ∈ F, g x ≤ c0 * f x) (m : Measure α) (c : ℝ≥0∞) (hc : c0 ≤ c)
    (hm : m = c⁻¹ • (μ.restrict F).withDensity g) :
    m ≤ (μ.restrict S).withDensity f := by
  sorry

end PartG

/-! ## Part A. `Long/Affine.lean`: `group_cost_sum`, `group_gap_bound`, `group_width_price`, `long_angle_bound`, `long_passage_bound` -/

section PartA
variable {n : ℕ}

/-- (AF1) Each centre, and each recorded predecessor time, carries a probability observation law supported on the filter:
`observation_normalization` (library, proved) applied to `(anchor, passage, time)` using `ObservationLower`, `fam.Valid` (second clause: retained, long,
clean, `time ∈ e`), and `previous = some t` means `t` is the time of another centre of the same passage (third clause). -/
theorem centre_normalization (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ q, let z := fam.centre q
      (IsProbabilityMeasure (normalizedObservation p a H s z.time c z.anchor) ∧
        normalizedObservation p a H s z.time c z.anchor (observationFilter p a H s z.time c z.anchor)ᶜ = 0) ∧
      ∀ t, z.previous = some t →
        IsProbabilityMeasure (normalizedObservation p a H s t c z.anchor) ∧
        normalizedObservation p a H s t c z.anchor (observationFilter p a H s t c z.anchor)ᶜ = 0 := by
  sorry

/-- (AF2) Tent-point times are interior: for `(i,s) ∈ groupTentPoints`, `s ∈ groupInterior` (`h(s) ≥ U/2 ≫ L²`, base `⊆ groupBase`, `s ± h(s)` inside). -/
theorem tentpoint_time_interior (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ z ∈ groupTentPoints p a H s fam K, z.2 ∈ groupInterior p a H s fam K := by
  sorry

/-! ### `group_cost_sum` -/

/-- (AC1) The velocity weight is `e^{C0}`-Lipschitz in the log: `‖w - w'‖ ≤ C0 → velocityWeight w ≤ exp C0 · velocityWeight w'`
(`w ↦ √(1+‖w‖²)` is 1-Lipschitz). -/
theorem velocityWeight_ratio {w w' : Pos} {C0 : ℝ} (h : ‖w - w'‖ ≤ C0) :
    velocityWeight w ≤ Real.exp C0 * velocityWeight w' := by
  sorry

/-- (AC2) `groupChi` is bounded by a constant times each member's weight on the interior: from `group_velocity_variation`, `group_diameter_assembly`
(`U ‖W‖ ≤ C`), `group_pair_comparison` (depth `≥ L²` so `‖W_{ij}(u)‖ ≤ 1`) and `velocityWeight_ratio`. -/
theorem group_chi_le (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      ∀ i ∈ groupLabels p a H s fam K, ∀ u ∈ groupInterior p a H s fam K,
        groupChi p a H s fam K b ≤ C * frameChi a H u b i := by
  sorry

/-- (AC3) Bounded time overlap of the interiors at a fixed scale: `⊆ base ⊆ [t_*-3U, t_*+3U]` meets `O(1)` cells, and a label lies in `≤ C` groups per cell
(`group_overlap_assembly`). -/
theorem group_time_overlap (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ (j : ℤ) (u : ℝ) (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale = j ∧ i ∈ groupLabels p a H s fam K ∧ u ∈ groupInterior p a H s fam K)).card : ℝ) ≤ C := by
  sorry

/-- (AC4) Nonnegativity of the metric energy (log-sum-exp is convex and smooth): `metricEnergy φ ctr R κ z h ≥ 0` for `ConvexLip φ`, `d ≥ 1`, `R, κ > 0`
(`softmax_test_facts`, `quad_nonneg_of_convex`, finite sum).  Hence `metricKinetic ≥ 0`, `metricChord ≥ 0` (integral of nonnegative). -/
theorem metricEnergy_nonneg {d : ℕ} (hd : 1 ≤ d) (φ : Space d → ℝ) (hφ : ConvexLip φ) (ctr z h : Space d)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) : 0 ≤ metricEnergy φ ctr R κ z h := by
  sorry

/-- (AC5) Bounded frame weights per group: `∑_{b ∈ F} groupChi K b ≤ C` for every finite `F` (`group_chi_le` at one interior `u`, `frame_weight_sum` of `FastProofs`). -/
theorem group_chi_frame_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ F : Finset Frame,
      ∑ b ∈ F, groupChi p a H s fam K b ≤ C := by
  sorry

/-- (AC6) The `κ/U` terms: `∑_{K at scale j} (∑_b χ_G(b)) |labels K| κ/U ≤ C k`.  Per cell `∑_K |labels K| ≤ C n` (`group_overlap_assembly`),
cells meeting `[0,Hs]` number `≤ 1 + 64 H s/(θ U)`, `n ≤ k` (`StressData.count`), `κ (1 + H T) ≤ 1` (`metricKappa = N^{-10(D+1)}`, `H ≤ 8 N^D`, `T ≤ N^{5/12}`... use `StressParams.Valid`), `U ≥ 1`. -/
theorem group_kappa_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ (F : Finset Frame) (j : ℤ),
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ F,
        groupChi p a H s fam K b * (((groupLabels p a H s fam K).card : ℝ) *
          (metricKappa p / heightUnit K.scale))) ≤ C * p.k := by
  sorry

/-- (AC7) Group integrals dominated by the frame-summed integrand: with `f_i(τ,b) ≥ 0` the F7 integrand,
`∑_{K at scale j} ∑_b χ_G(b) ∑_{i ∈ labels K} ∫_{int K} f_i(τ,b) ≤ C ∫_{[0,Hs]} ∑_b ∑_i χ_i(τ,b) f_i(τ,b)`:
`group_chi_le`, `group_time_overlap`, Tonelli for the finite sums, nonnegativity from `metricEnergy_nonneg`. -/
theorem group_cost_integral (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ tests : FrameTests d,
      (∀ b ∈ tests.frames, ConvexLip (tests.test b)) → ∀ j : ℤ,
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * ∑ i ∈ groupLabels p a H s fam K,
          ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)) ≤
      C * ∫ τ in Icc 0 (H * s), ∑ b ∈ tests.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l) := by
  sorry

/-! ### `group_gap_bound` -/

/-- (GB1) Barycentre integrability and probability: `groupObservation` is `normalizedObservation` at the minimal centre (`centre_normalization`; the group has
a centre, `Finset.min'`); `frameZ` is continuous on the prefix (`a.x` continuous) hence bounded on `[0,Hs]`, and the law is supported in the prefix (`observationFilter ⊆ [0,Hs]×univ`). -/
theorem groupObservation_facts (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      IsProbabilityMeasure (groupObservation p a H s c fam K) ∧
      Integrable (fun z : ℝ × Fin n => frameZ a P H z.1 b z.2) (groupObservation p a H s c fam K) := by
  sorry

/-- (GB2) Convexity: if `g` is integrable for a probability measure `μ` and a.e. in a closed ball then `∫ g ∈` the ball (`Convex.integral_mem`). -/
theorem integral_mem_closedBall {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (hg : Integrable g μ) (c : E) (R : ℝ)
    (hmem : ∀ᵐ x ∂μ, g x ∈ Metric.closedBall c R) : ∫ x, g x ∂μ ∈ Metric.closedBall c R := by
  sorry

/-- (GB3) Gap along the time path of label `i` then along the chord `i → l`: for `ξ` in the unit ball, `Z_i(t), Z_i(s), Z_l(s)` in the metric ball (F7 first conjunct;
here an hypothesis), `κ = metricKappa`, `R = metricRadius`:
`gap_ξ(Z_l(s)) + κ ≤ 2 (gap_ξ(Z_i(t)) + κ) + 2C (|s-t| ∫_{[t,s]} metricKinetic_i + metricChord_{il}(s))`
(`convex_gap_metric` twice, `(x+y)² ≤ 2x²+2y²`, `gapMetric² = κ + gap`, `Z' = frameH` for the path and `Z' = Z_i - Z_l` for the chord). -/
theorem gap_square_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame)
      (φ : Space (d + 1) → ℝ), StressData p a → 0 < H → ConvexLip φ → ∀ ξ ∈ Metric.closedBall (0 : Space (d + 1)) 1,
      ∀ (i l : Fin n) (t s : ℝ), 0 ≤ t → 0 ≤ s → t ≤ H * p.T → s ≤ H * p.T →
      (∀ τ ∈ uIcc t s, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) + metricKappa p ≤
        2 * (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) + metricKappa p) +
        2 * C * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l) := by
  sorry

/-- (GB4) Integration against a dominated observation law: if `m ≤ (observationBase n).restrict (I ×ˢ univ) |>.withDensity (ofReal ∘ w)` then for measurable `g ≥ 0`
`∫⁻ g ∂m ≤ ∑_l ∫⁻_{u ∈ I} ofReal (w (u,l)) g (u,l)` (`Measure.prod_apply`/`lintegral_prod`, `lintegral_count`, `lintegral_mono'` for `m ≤ m'`). -/
theorem lintegral_dominated_sum {n : ℕ} (I : Set ℝ) (hI : MeasurableSet I) (w : ℝ × Fin n → ℝ) (hw : Measurable w)
    (m : Measure (ℝ × Fin n))
    (hm : m ≤ ((observationBase n).restrict (I ×ˢ univ)).withDensity (fun y => ENNReal.ofReal (w y)))
    (g : ℝ × Fin n → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂m ≤ ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (w (u, l)) * g (u, l) := by
  sorry

/-- (GB5) A barycentre is a minimiser of the mean gap among all slopes: for `ω` probability on `α`, `Z` integrable with values in a ball `B(c,R)`,
`zG = ∫ Z dω`, `ξ ∈ supportSlopes φ zG` (so `supportCost ξ = ξ·zG - φ zG`), every `ξ'` has `∫ gap_{ξ'}(Z) ≥ ∫ gap_ξ(Z) = ∫ φ(Z) - φ(zG)`.
(`supportCost ≥ ξ'·zG - φ zG` since `zG ∈ B` and linearity of the integral.) -/
theorem mean_gap_minimal {α : Type*} [MeasurableSpace α] {d : ℕ} (ω : Measure α) [IsProbabilityMeasure ω]
    (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ) (Z : α → Space d) (hZ : Integrable Z ω)
    (hball : ∀ x, Z x ∈ Metric.closedBall c R) (hφZ : Integrable (fun x => φ (Z x)) ω)
    (ξ : Space d) (hξ : ξ ∈ supportSlopes φ (∫ x, Z x ∂ω)) (ξ' : Space d) :
    (∫ x, supportGap φ c ξ (Z x) R ∂ω) = (∫ x, φ (Z x) ∂ω) - φ (∫ x, Z x ∂ω) ∧
    (∫ x, supportGap φ c ξ (Z x) R ∂ω) ≤ ∫ x, supportGap φ c ξ' (Z x) R ∂ω := by
  sorry

/-- (GB6) Gap of the observed marks against a slope supporting at an anchor point: for a tent point `z`, a label `i`, `t ∈ interior`, `ξ ∈ supportSlopes φ (Z_i(t))` (gap `0` at `Z_i(t)`),
`∫⁻ ofReal(supportGap ξ (Z y)) ∂ normalizedObservation z ≤ ofReal (C L^A U groupLabelCost i)`.  `gap_square_bound`, `observer_density_pointwise`
(via `withDensity_dominated`), `lintegral_dominated_sum` with `w = C U/η · markedWeight`, and `η⁻¹ = L^8`. -/
theorem gap_observed_anchor_slope (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
    ∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ supportSlopes φ (frameZ a P H t b i),
    ∀ z ∈ groupTentPoints p a H s fam K,
      (∫⁻ y, ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p))
        ∂normalizedObservation p a H s z.2 c z.1) ≤
      ENNReal.ofReal (C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
  sorry

/-- (GB7) Conjunct (a) of `group_gap_bound`: `GB1`, `GB2` (barycentre in the ball, F7), `GB5` (mean gap of any `ξ ∈ groupSlopes` is `≤` the mean gap of a slope supporting at `Z_i(t)`),
`GB6` integrated against the common law (the first centre's tent point), then `gap_square_bound` backwards from `Z_l(s)` to `Z_i(t)` integrated against the common law (dominated as in `GB6`). -/
theorem gap_group_slopes (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
      ∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ groupSlopes p a P H s c fam K b φ,
        supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) ≤
          C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
  sorry

/-- (GB8) Conjunct (b) of `group_gap_bound`: pointwise `gap_ξ(Z_l(s)) + κ ≤ 2(gap_ξ(Z_i(t_*)) + κ) + 2C(...)` for every `ξ ∈ groupSlopes` (`gap_square_bound`), take the sup over the
compact set of slopes (a measurable function of `y`: sup of a jointly continuous function over a compact set, `IsCompact.continuous_sSup`), `gap_group_slopes` at `t = t_*`, then
the integral bound of `GB6`. -/
theorem gap_sup_integral (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
      ∀ z ∈ groupTentPoints p a H s fam K,
        (∫⁻ y, ENNReal.ofReal (sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ))
          ∂normalizedObservation p a H s z.2 c z.1) ≤
        ENNReal.ofReal (C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
  sorry

/-! ### `group_width_price` -/

/-- (WP1) Width and four gaps (pure convexity): for `z, z'` in the ball `B(c,R)` and slopes `ξ, ξ'` of `φ` at points of the ball,
`(ξ - ξ')·(z - z') ≤ gap_ξ(z') + gap_ξ'(z)`, and `|(ξ - ξ')·(z - z')| ≤ gap_ξ(z)+gap_ξ(z')+gap_ξ'(z)+gap_ξ'(z')`
(`supportGap ≥ 0` on the ball, the affine constants `supportingCost` cancel exactly). -/
theorem slope_difference_gap {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (z z' ξ ξ' : Space d) (hz : z ∈ Metric.closedBall c R) (hz' : z' ∈ Metric.closedBall c R) :
    |inner ℝ (ξ - ξ') (z - z')| ≤ supportGap φ c ξ z R + supportGap φ c ξ z' R +
      supportGap φ c ξ' z R + supportGap φ c ξ' z' R := by
  sorry

/-- (WP2) Time-row width (first conjunct): `(ξ-ξ')·y_G = (1/m) ∑_i (ξ-ξ')·(Z_i(t_*+U/8) - Z_i(t_*-U/8)) ≤ (1/m) ∑_i 4 · (gaps) ≤ C L^A U A_G/m`;
`t_* ± U/8 ∈ interior` (`group_inner_contains`), `WP1`, `gap_group_slopes`, sum of labels costs `= A_G` (`κ/U·U = κ` terms included in `groupLabelCost`), `sSup` of widths. -/
theorem group_time_row_width (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
      let b := assignedFrame p a H s fam K
      width (groupSlopes p a P H s c fam K b φ) (groupTimeRow p a P H s fam K b) ≤
        C * (logScale p.N) ^ A * heightUnit K.scale * groupCost p a P H s fam K b φ /
          ((groupLabels p a H s fam K).card : ℝ) := by
  sorry

/-- (WP3) Incident widths of one centre: with `ρ ≥ 1/2` at the Dirac endpoints (`DeepExcursion`: `r(e.1) = r(e.2) = ρ`) the chord is `ρ (0,Pn)`, so the width is `≤ 4(gaps)/ρ`;
at an observed `(s,l)` with `r > observationRadius = c η^{1/σ}` the chord is `r (0,Pv)`; `WP1`, `tentpoint_time_interior`, `gap_group_slopes` (anchor/companion at the centre or predecessor time),
`gap_sup_integral` (observed mark), `1/observationRadius = c⁻¹ L^{8/σ}`. -/
theorem centre_incident_width (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
    ∀ q ∈ groupCentres p a H s fam K,
      let b := assignedFrame p a H s fam K
      let slopes := groupSlopes p a P H s c fam K b φ
      incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) ≤
      C * (logScale p.N) ^ A * heightUnit K.scale *
        (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
          groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
  sorry

/-- (WP4) Counting: `∑_{q ∈ Q} (f(anchor q) + f(companion q)) ≤ 4 m ∑_{i ∈ labels} f i` for `f ≥ 0` when each label is incident to `≤ 4 m'`-many... precisely if
`Q ⊆ centres`, `anchor, companion ∈ labels`, `#{q ∈ Q | anchor q = i ∨ companion q = i} ≤ M` for all `i`, then the sum is `≤ M ∑_{i ∈ labels} f i`
(anchor `≠` companion; swap the sums).  Used with `M = 4 |labels|` (`group_incidence_assembly`). -/
theorem incidence_sum_le {ι : Type*} (Q : Finset ι) (labels : Finset (Fin n)) (anc comp : ι → Fin n)
    (hanc : ∀ q ∈ Q, anc q ∈ labels) (hcomp : ∀ q ∈ Q, comp q ∈ labels) (hne : ∀ q ∈ Q, anc q ≠ comp q)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (M : ℝ)
    (hM : ∀ i ∈ labels, ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) ≤ M) :
    ∑ q ∈ Q, (f (anc q) + f (comp q)) ≤ M * ∑ i ∈ labels, f i := by
  sorry

/-- (WP5) Determinant of the three rows (time row with time coordinate `τ`, two purely spatial rows): `|det| = |τ| · planeCross P v w`
(`spaceTimeVector`, expansion along the first coordinate; Lagrange identity `‖a‖²‖b‖² - ⟨a,b⟩² = (a₁b₂ - a₂b₁)²` for `Space 2`). -/
theorem det_time_row (P : CoordinateProj 2) (τ : ℝ) (x v w : Pos) :
    |Matrix.det (fun i j : Fin 3 => (![spaceTimeVector τ (projection P x), spaceTimeVector 0 (projection P v),
      spaceTimeVector 0 (projection P w)] i) j)| = |τ| * planeCross P v w := by
  sorry

/-- (WP6) Volume times plane angle of one centre: from `determinant_widths` (X5) for `K = slopes` compact nonempty (`supportSlopes_compact`, the barycentre is a point),
`WP5` with `τ = U/4`, the time-row width bound `B0`, and integration of the product of two independent widths (Fubini for the iterated integral defining `planeAngle`):
`(U/4) · vol(K) · planeAngle q ≤ B0 · incidentWidth (incoming) · incidentWidth (outgoing)`. -/
theorem plane_angle_volume (P : CoordinateProj 2) (K : Set (Space 3)) (hK : IsCompact K) (hK' : K.Nonempty)
    (y0 : Space 3) (τ B0 : ℝ) (hτ : 0 < τ) (hy0 : ∃ x : Space 2, y0 = spaceTimeVector τ x) (hB0 : width K y0 ≤ B0)
    (μin μout : Measure Pos) [IsProbabilityMeasure μin] [IsProbabilityMeasure μout]
    (hin : ∀ᵐ v ∂μin, ‖v‖ = 1) (hout : ∀ᵐ v ∂μout, ‖v‖ = 1)
    (hmin : Integrable (fun v => width K (spaceTimeVector 0 (projection P v))) μin)
    (hmout : Integrable (fun v => width K (spaceTimeVector 0 (projection P v))) μout) :
    τ * (volume K).toReal * (∫ v, ∫ w, planeCross P v w ∂μout ∂μin) ≤
      B0 * incidentWidth P K μin * incidentWidth P K μout := by
  sorry

/-- (WP7) Algebra of the cube: from `|K| s ≤ ... ` per centre: given `m ≥ 1`, `A ≥ 0`, `W⁻_q, W⁺_q ≥ 0`, `D_q ∈ [0,1]`, `κ0 := |K| D_q ≤ Λ (A/m) W⁻_q W⁺_q` for all `q`
and `∑_q (W⁻_q + W⁺_q) ≤ Λ U m A`, with `ell U² m ≤ Λ`: `(ell |K| (∑ D_q)²)^{1/3} ≤ C(Λ) A`.
(`D_q ≤ √D_q`, `√(W⁻W⁺) ≤ (W⁻+W⁺)/2`, `|K|(∑ D)² ≤ Λ² U² m A³ ...`, cube root.) -/
theorem cube_root_combination (Λ ell U m A K : ℝ) (hΛ : 1 ≤ Λ) (hell : 0 < ell) (hU : 0 < U) (hm : 1 ≤ m) (hA : 0 ≤ A)
    (hK : 0 ≤ K) {ι : Type*} (Q : Finset ι) (D Wm Wp : ι → ℝ) (hD0 : ∀ q ∈ Q, 0 ≤ D q) (hD1 : ∀ q ∈ Q, D q ≤ 1)
    (hW : ∀ q ∈ Q, 0 ≤ Wm q ∧ 0 ≤ Wp q) (hq : ∀ q ∈ Q, K * D q ≤ Λ * (A / m) * (Wm q * Wp q))
    (hsum : ∑ q ∈ Q, (Wm q + Wp q) ≤ Λ * U * m * A) (hcount : ell * U ^ 2 * m ≤ Λ) :
    (ell * K * (∑ q ∈ Q, D q) ^ 2) ^ (1 / 3 : ℝ) ≤ (4 * Λ ^ 3) * A := by
  sorry

/-! ### `long_angle_bound` -/

/-- (AB1) The assigned frame is close to the anchor velocity: `‖V_anchor(t_*) - frameVec b‖ ≤ √3/2` (`b = ⌊V + 1/2⌋`), so `groupChi ≥ c0 > 0` (`t_* ∈ interior`, `velocityWeight`), and
`‖frameVec b‖ ≤ N^{D+2}` for `N` large (`‖V‖ ≤ N^D` by `StressData` / `speedScale`). -/
theorem assigned_frame_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ‖frameVec (assignedFrame p a H s fam K)‖ ≤ (p.N:ℝ)^(p.D+2) ∧
      c0 ≤ groupChi p a H s fam K (assignedFrame p a H s fam K) := by
  sorry

/-- (AB2) `|v × w| ≤ ∑` of the plane minors: `crossNorm v w ≤ ∑_{P : Fin 2 ↪ Fin 3} planeCross P v w` (Lagrange: `crossNorm² = ∑` of the three squared minors, each coordinate
plane appears twice in the sum over embeddings, so the sum is `≥ 2 ·` the sum over planes). -/
theorem crossNorm_le_planeCross_sum (v w : Pos) :
    crossNorm v w ≤ ∑ P : CoordinateProj 2, planeCross P v w := by
  sorry

/-- (AB3) `(x_1 + ... + x_r)^{2/3} ≤ x_1^{2/3} + ... + x_r^{2/3}` for `x_i ≥ 0`. -/
theorem sum_rpow_two_thirds_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ S, x i ^ (2 / 3 : ℝ) := by
  sorry

/-- (AB4) Allocation at one scale, one frame, one plane (X1): the groups `G` of scale `j` with assigned frame `b`, weights `a_G = s_G/s_b`, `s_G = groupPlaneSum`,
`s_b = ∑ s_G > 0`; points `z_G = groupBary`.  `atomic_support_volume` gives `φ_b` with `vol(slopes φ_b z_G) ≥ a_G vol(ball)`.  Then with `group_width_price` (3rd conjunct, `ConvexLip φ_b`):
`ell^{1/3} s_b^{2/3} ≤ C L^A ∑_G A_G(φ_b)`, and `group_cost_sum` for the single-frame test family (`χ_G ≥ c0`, `assigned_frame_facts`) gives `∑_G A_G(φ_b) ≤ C L J`
after summing over the frames `b` (the tests `φ_b` of different frames are independent).  Statement: summed over frames `b` at scale `j`, plane `P`. -/
theorem scale_plane_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam → ∀ j : ℤ,
      ell p H * (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j),
        groupPlaneSum p a P H s c fam K) ≤
      C * (logScale p.N) ^ A * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3 / 2 : ℝ) := by
  sorry

/-- (AB5) Number of scales: `#{j | ∃ K ∈ groupKeys, K.scale = j} ≤ C L`: `U = heightUnit j ≤ h ≤ H s/θ ≤ 8 N^{2D}/θ` (a centre's height is `≤ (duration)/θ`) and
`U ≥ 1/2 · √(η/(k ell)) > 1` (`tent_height_facts`, `k ell ≤ N^{-Δ}`), so `j ∈ [0, log₂(8N^{2D}/θ)]`. -/
theorem scale_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
      (((groupKeys p a H s fam).image (fun K => K.scale)).card : ℝ) ≤ C * logScale p.N := by
  sorry

/-- (AB6) Telescoping of angle costs by planes: `∑_q angleCost q = ∫∫ crossNorm ≤ ∑_P ∑_q ∫∫ planeCross P = ∑_P ∑_K groupPlaneSum P K`
(`AB2`, `Finset.sum_comm`, linearity of the integral; integrability of the bounded `crossNorm`, `planeCross`).  Every centre lies in exactly one group (`centreKey`). -/
theorem angle_cost_le_plane_sums {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c : ℝ) (fam : CentreFamily n)
    (hunit : ∀ q, (∀ᵐ v ∂incomingLaw p a H s c (fam.centre q), ‖v‖ = 1) ∧
      (∀ᵐ v ∂outgoingLaw p a H s c (fam.centre q), ‖v‖ = 1))
    (hprob : ∀ q, IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) ∧
      IsProbabilityMeasure (outgoingLaw p a H s c (fam.centre q))) :
    ∑ q, angleCost p a H s c (fam.centre q) ≤
      ∑ P : CoordinateProj 2, ∑ K ∈ groupKeys p a H s fam, groupPlaneSum p a P H s c fam K := by
  sorry

/-! ### `long_passage_bound` -/

/-- (PB1) Vector decomposition (pure): for `n, n'` unit vectors, `u, u'` the spatial coefficient (`g, g'` real gradients components): with
`vec(g, n) := ⟨p, g⟩ • n` where `p = (0,Pn)`:
`‖vec(g',n') - vec(g,n)‖ ≤ |⟨p',g' - ξ'⟩| + |⟨p,g-ξ⟩| + ‖vec(ξ',n') - vec(ξ,n)‖`, and for a common slope `ξ = ξ'`: `‖vec(ξ,n') - vec(ξ,n)‖ ≤ crossNorm n n'`
(`rankOne_sine`: `‖n'⊗n' - n⊗n‖ = sineAngle`; `‖Pᵀξ‖ ≤ 1`).  Stated for the library `excursionVector`-like expression. -/
theorem vec_slope_change {d : ℕ} (P : CoordinateProj d) (ξ : Space (d + 1)) (hξ : ‖ξ‖ ≤ 1) (n n' : Pos)
    (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) :
    ‖(inner ℝ (spaceTimeVector 0 (projection P n')) ξ) • n' - (inner ℝ (spaceTimeVector 0 (projection P n)) ξ) • n‖ ≤
      crossNorm n n' := by
  sorry

/-- (PB2) Slope switch at a fixed link direction: `|⟨(0,Pv), ξ - ξ'⟩| = |⟨Z_i(s) - Z_l(s), ξ - ξ'⟩|/r` and `WP1` give
`∫ |⟨(0,Pv), ξ-ξ'⟩| dν_z ≤ (1/ρ_*)·(gaps of ξ, ξ' at the observed marks)`; for two groups `K, K'` having `z` among their tent points,
`ξ ∈ groupSlopes K`, `ξ' ∈ groupSlopes K'`: integral `≤ C L^A (U_K cost_K + U_{K'} cost_{K'})` (`gap_sup_integral` for both groups). -/
theorem slope_switch_cost (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) → ∀ φ : Space (d+1) → ℝ, ConvexLip φ →
    ∀ K ∈ groupKeys p a H s fam, ∀ K' ∈ groupKeys p a H s fam,
    ∀ z ∈ groupTentPoints p a H s fam K, z ∈ groupTentPoints p a H s fam K' →
    ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ξ' ∈ groupSlopes p a P H s c fam K' b φ,
      (∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')| ∂directionLaw p a H s z.2 c z.1) ≤
        C * (logScale p.N) ^ A *
          (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1 +
            heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) := by
  sorry

/-- (PB3) Endpoint replacement (D7): for `ξ ∈ supportSlopes φ zG`, `z₀,z₁` the marks `Z_i(τ), Z_j(τ)` at `τ = e.1` or `e.2`, `r = ρ ≥ 1/2`:
`∫₀¹ ‖excursionVector τ b φ i j u - vec(ξ,n)‖ du ≤ (2/ρ)(gap_ξ(z₀) + gap_ξ(z₁))` where `gap` is the Bregman gap `φ z - φ zG - ξ·(z - zG)`
(`chord_slack`; `z₁ - z₀ = ±r (0,Pn)`, `‖n‖ = 1`; `supportGap = Bregman gap` when `zG` is in the ball, `ξ ∈ ∂φ(zG)`). -/
theorem endpoint_gradient_replacement {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ ρ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : scaledR a H τ i j = ρ) (hρ : 1 / 2 ≤ ρ)
    (hn : ‖scaledN a H τ i j‖ = 1) (zG ξ : Space (d + 1)) (hξ : ξ ∈ supportSlopes φ zG) :
    (∫ u in Icc (0 : ℝ) 1, ‖excursionVector a P H τ b φ i j u -
        (inner ℝ (frameP a P H τ i j) ξ) • scaledN a H τ i j‖) ≤
      (2 / ρ) * ((φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) +
        (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG))) := by
  sorry

/-- (PB4) Per-passage affine cost: for a clean long retained passage `(i,j,e)` and a frame `b` with `‖frameVec b‖ ≤ N^{D+2}`, a test `φ` (`ConvexLip`), with centres `q_0, ..., q_{m-1}` of the passage
and groups `G_r = centreKey q_r`: `min(χ_i(e.1,b), χ_i(e.2,b)) ∫₀¹ ‖vec(e.2) - vec(e.1)‖ ≤
C L^A ∑_r χ_{G_r}(b) (U_r (cost_{G_r}(anchor) + cost_{G_r}(companion)) + ...) + C ∑_r angleCost q_r` — precise form: the right side is
`C L^A ∑_{r} χ_{G_r}(b) (incidentWidth-type terms)`; to avoid defining new objects state the sum over the centres of the passage of
`χ_{G(q)}(b) · U_{G(q)} · (groupLabelCost anchor + groupLabelCost companion)` plus the angle costs `angleCost q` (direction changes at a fixed slope cost `crossNorm`, in expectation over
the independent link directions; the frame sum of the weights is `≤ C` by `group_chi_frame_sum`).  Uses `PB1`, `PB2`, `PB3`, `min χ ≤ C χ_G` (`cleanLong`, `∫‖V'‖ ≤ 1`, `group_chi_le`). -/
theorem passage_affine_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ (tests : FrameTests d), tests.Valid →
    (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e →
      excursionAffine a P H tests i j e ≤
        C * (logScale p.N) ^ A * ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
          ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
            (heightUnit (centreKey p a H s (fam.centre q)).scale *
              (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
               groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)) +
        C * ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), angleCost p a H s c (fam.centre q) := by
  sorry

/-- (PB5) The direction term of `levelBudget`: same chain of links as in `PB4`, without slopes. For unit vectors `|u × w| ≤ |u × v| + |v × w|`;
induction on the centres of the passage, integrating one link at a time (the incoming law of a centre is the outgoing law of the previous one). -/
theorem passage_direction_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e →
      excursionDirection a H i j e ≤
        ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), angleCost p a H s c (fam.centre q) := by
  sorry

end PartA

/-! ## Part E. `Long/Endgame.lean`: `negative_from_occupation`, `prefix_input_from_occupation`, `block_work_rescaled` -/

section PartE
variable {n : ℕ}

/-- (EG1) Rescaling of the local count: `localCountM a H τ i = localCountM a 1 (τ/H) i` (`scaledR a H τ = relR a (τ/H) = scaledR a 1 (τ/H)`; unfold). -/
theorem localCountM_rescale (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    localCountM a H τ i = localCountM a 1 (τ / H) i := by
  sorry

/-- (EG2) Occupation gives a pointwise bound on the prefix: for `τ ∈ [0,Hs]`, `prefixFullM ≤ prefixLocalM + C L⁴` (`EG1`, `ExteriorOccupation` at `τ/H ∈ [0,s] ⊆ [0,T]`; outside `[0,Hs]` both vanish). -/
theorem prefixFull_le_local_add {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a) (C : ℝ)
    (hocc : ExteriorOccupation p a full C) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (τ : ℝ) :
    prefixFullM p a full H s τ i ≤ prefixLocalM a H s τ i + (if τ ∈ Icc 0 (H * s) then C * (logScale p.N) ^ 4 else 0) := by
  sorry

/-- (EG3) The integral of a tent over `ℝ` is `h²` (`0 ≤ h`): two triangles. -/
theorem tent_integral (t h : ℝ) (hh : 0 ≤ h) : ∫ u, tent t h u = h ^ 2 := by
  sorry

/-- (EG4) Tent budget with an additive occupation term (pure real analysis): `0 ≤ Mf ≤ Ml + X` pointwise on `ℝ`, `ell > 0`, `ell h² ≤ η`, `ell ∫ tent Ml ≤ η`,
all integrable: `ell ∫ tent Mf ≤ η (1 + X)`... precisely `ell ∫ tent Mf ≤ η + X η` (`tent_integral`, `ell X h² ≤ X η`). -/
theorem tent_budget_add (t h ell η X : ℝ) (hell : 0 < ell) (hh : 0 ≤ h) (hX : 0 ≤ X) (Ml Mf : ℝ → ℝ)
    (hMf : ∀ u, 0 ≤ Mf u) (hle : ∀ u, Mf u ≤ Ml u + X)
    (hi1 : Integrable (fun u => tent t h u * Ml u)) (hi2 : Integrable (fun u => tent t h u * Mf u))
    (hh1 : ell * h ^ 2 ≤ η) (hh2 : ell * ∫ u, tent t h u * Ml u ≤ η) :
    ell * ∫ u, tent t h u * Mf u ≤ η + X * η := by
  sorry

/-- (EG5) Large-`N` absorption: for `C ≥ 0` there is `N₀` with `L⁻⁸ (1 + C L⁴) ≤ L⁻¹` for `N ≥ N₀` (`logScale N → ∞`; `L⁻⁷ + C L⁻⁴ ≤ 1`). -/
theorem eta_occupation_small (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (logScale N) ^ (-8 : ℤ) * (1 + C * (logScale N) ^ 4) ≤ (logScale N) ^ (-1 : ℤ) := by
  sorry

/-- (EG6) Prefix-by-prefix transfer: the negative budget at `(i,j,e,t)` follows from `EG2`, `EG4` with `Ml = prefixLocalM`, `Mf = prefixFullM`, `X = C L⁴`, `tent_height_facts`
(`ell h² ≤ η`, `ell ∫ tent prefixLocalM ≤ η`), `EG5`; integrability: `prefixFullM`, `prefixLocalM` are bounded by `N` and vanish outside `[0,Hs]`, measurable (`continuous` on the prefix).
This is the library theorem `negative_from_occupation`; the statement is not repeated. -/
theorem negative_budget_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (full : FullStress p a)
    (hfull : full.Valid p a) (C : ℝ) (hC : 0 ≤ C) (hocc : ExteriorOccupation p a full C) {H s : ℝ} (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (i : Fin n) (t : ℝ) (X : ℝ) (hX : X = C * (logScale p.N) ^ 4) :
    ell p H * ∫ u, tent t (tentHeight p a H s t i) u * prefixFullM p a full H s u i ≤
      tentEta p + X * tentEta p := by
  sorry

/-- (EG7) `ell ≤ λ` on a speed scale (`H ≥ 1`, `ell = λ/H²`), so `√ell ≤ √λ`, `ell ≤ λ`. -/
theorem ell_le_lam (p : StressParams) (H : ℝ) (hH : speedScale p H) (hlam : 0 ≤ p.lam) : ell p H ≤ p.lam := by
  sorry

/-- (EG8) Fast or long, additively: if every retained excursion is fast or long then
`levelBudget select-True ≤ levelBudget fast + levelBudget long` (indicator `≤` sum of indicators, `ENNReal.tsum_add`, `mul_add`). -/
theorem levelBudget_le_fast_add_long {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H s rho c : ℝ)
    (tests : FrameTests d) (hfl : ∀ i j e, i < j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e ∨ longPassage p a H s i e) :
    levelBudget p a P H s rho tests (fun _ _ _ => True) ≤
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) +
      levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) := by
  sorry

/-- (EG9) A uniform bound on all level budgets bounds `excursionBudget` (`sSup` of `∫⁻_{[1/2,1]}`): if `levelBudget ... ≤ ofReal B0` for every
`d ∈ {1,2}`, `P`, `H` with `speedScale`, `ρ ∈ [1/2,1]`, valid `tests`, then `excursionBudget p a s ≤ ofReal B0 / 2`. -/
theorem excursionBudget_le_of_levelBudget {n : ℕ} (p : StressParams) (a : StressPaths n) (s B0 : ℝ) (hB0 : 0 ≤ B0)
    (h : ∀ (d : ℕ), (d = 1 ∨ d = 2) → ∀ (P : CoordinateProj d) (H : ℝ), speedScale p H → ∀ rho ∈ Icc (1/2:ℝ) 1,
      ∀ tests : FrameTests d, tests.Valid →
      levelBudget p a P H s rho tests (fun _ _ _ => True) ≤ ENNReal.ofReal B0) :
    excursionBudget p a s ≤ ENNReal.ofReal B0 := by
  sorry

/-- (EG10) Logarithmic absorption: `A ≥ 0`, `ε > 0`: `∃ N₀, ∀ N ≥ N₀, (logScale N)^A ≤ N^ε` and `logScale N ≤ N^ε`. -/
theorem log_power_absorb (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (logScale N) ^ A ≤ (N : ℝ) ^ ε := by
  sorry

/-- (EG11) Core of `prefix_input_from_occupation`: for each `s ∈ [0,T]` the excursion budget is `≤ C L^A (N^{σ/2} √λ J^{3/2} + λ J²)`:
`negative_from_occupation` (all `H, s, ρ`), `long_or_fast` (every `c > 0`; take the `c` of `fast_passage_bound`), `levelBudget_le_fast_add_long`,
`fast_passage_bound` (`d ∈ {1,2}`), `long_passage_bound`, `ell_le_lam`, `excursionBudget_le_of_levelBudget`.  Uses `p.T ≤ N^{5/12}`.  `stressJReal` finite by `stress_action_bound`. -/
theorem excursion_budget_from_parts (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N:ℝ)^(5/12:ℝ) →
    ∀ full : FullStress p a, full.Valid p a → ExteriorOccupation p a full Cocc →
    ∀ s ∈ Icc 0 p.T,
      (excursionBudget p a s).toReal ≤ C * (logScale p.N) ^ A *
        ((p.N:ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ) + p.lam * (stressJReal p a s) ^ 2) := by
  sorry

/-- (EG12) Dimensionless block scaling: `λ = s²/W²` gives `W² √λ = W s` and `W² λ = s²` (`W, s > 0`; `bumpW`, `scatterS`, `localLambda` positivity). -/
theorem block_scaling {W s lam : ℝ} (hW : 0 < W) (hs : 0 < s) (hlam : lam = s ^ 2 / W ^ 2) :
    W ^ 2 * Real.sqrt lam = W * s ∧ W ^ 2 * lam = s ^ 2 := by
  sorry

/-- (EG13) `bumpW δ N > 0`, `scatterS δ N > 0` for `N ≥ 1` (`charge`, `coreRadius` positive: grep their definitions) and `p.lam = localLambda δ N = scatterS² / bumpW²` (`rfl`). -/
theorem block_params_pos (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) : 0 < bumpW δ N ∧ 0 < scatterS δ N := by
  sorry

/-- (EG14) Absorption of the logarithm: for `δ > 0`, `∃ N₀, ∀ N ≥ N₀, logScale N + N^{δ/4} ≤ 2 N^{δ/4}` (`log_power_absorb` with `A = 1`). -/
theorem log_add_pow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → logScale N + (N : ℝ) ^ (δ / 4) ≤ 2 * (N : ℝ) ^ (δ / 4) := by
  sorry

end PartE

/-! ## Part D. `long_discard_budget` -/

section PartD
variable {n : ℕ}

/-- The cell predicates of `cleanLong` (clauses 2-4), indexed by anchor `i`, scale index `jS` and cell index `c`. -/
def cellBoundary (H s : ℝ) (jS c : ℤ) : Prop :=
  ¬ (longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s))

def cellExterior (p : StressParams) (a : StressPaths n) (H s : ℝ) (i : Fin n) (jS c : ℤ) : Prop :=
  longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s) ∧
    negativeLimit p < ∫ u in longCellExtended (heightUnit jS) c, ‖a.f (u / H) i‖ / H ^ 2

def cellRapid (p : StressParams) (a : StressPaths n) (H s : ℝ) (i : Fin n) (jS c : ℤ) : Prop :=
  longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s) ∧
    obsKappa < 2 * ell p H * heightUnit jS / tentEta p * ∫ u in longCellExtended (heightUnit jS) c, fastObsM a H u i

/-- Index set of cells at a scale `1 ≤ jS ≤ J0` whose core `[c·cl, (c+1)·cl)` meets the prefix `[0, H s]`. -/
def prefixCell (H s : ℝ) (J0 : ℝ) (x : ℤ × ℤ) : Prop :=
  1 ≤ x.1 ∧ (x.1 : ℝ) ≤ J0 ∧
    (Ico ((x.2 : ℝ) * cellLength (heightUnit x.1)) (((x.2 : ℝ) + 1) * cellLength (heightUnit x.1)) ∩ Icc 0 (H * s)).Nonempty

/-- (DB0) Scale range: a retained long passage has `1 ≤ heightIndex(h(t)) ≤ C L` for `t ∈ e`.
Lower: `U > h/2 ≥ ½ √(η/(k ell)) ≥ 2` (`tent_height_facts`, `k ell ≤ λ k ≤ N^{-Δ}`, `η = L⁻⁸`); upper: `h ≤ sup_e h ≤ (e.2 - e.1)/θ ≤ H T/θ ≤ 8 N^{2D}·200`
(`longPassage`, `H ≤ 8N^D`, `T ≤ N^D` from `StressParams.Valid`), `log₂(N^{2D}) = O(L)`. -/
theorem long_scale_range (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
    ∀ t ∈ Icc e.1 e.2, 1 ≤ heightIndex (tentHeight p a H s t i) ∧
      ((heightIndex (tentHeight p a H s t i) : ℤ) : ℝ) ≤ C * logScale p.N := by
  sorry

/-- (DB1) Case split (logic): a long passage that is not clean either has `∫_e (‖acc_i‖ + ‖acc_j‖) > 1` or some `t ∈ e` has a bad cell
(boundary, exterior or rapid) at `(heightIndex h(t), longCellIndex U t)`. Unfold `cleanLong`, `longCellIndex`, `heightUnit`. -/
theorem not_clean_cases {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (i j : Fin n) (e : ℝ × ℝ)
    (h : ¬ cleanLong p a H s i j e) :
    (1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖) ∨
    ∃ t ∈ Icc e.1 e.2,
      let jS := heightIndex (tentHeight p a H s t i)
      let c := longCellIndex (heightUnit jS) t
      cellBoundary H s jS c ∨ cellExterior p a H s i jS c ∨ cellRapid p a H s i jS c := by
  sorry

/-- (DB2) Incidence counting (from `observation_incidence`): for any family of predicates `Pred i jS c`,
`ofReal ell * ∑_i ∑_j ∑'_e [i<j ∧ retained ∧ long ∧ ∃ t ∈ e, Pred i (heightIndex h(t)) (longCellIndex U t)] ≤
 ∑_i ∑'_{x : ℤ×ℤ} [prefixCell H s J0 x ∧ Pred i x.1 x.2] · ofReal (C η / U_x²)`, provided `J0` bounds the scale range (`long_scale_range`).
Union bound over `x`, the cell of any `t ∈ e ⊆ [0,Hs]` meets the prefix, `ell · (C η/(ell U²)) = C η/U²`. -/
theorem incidence_count (D Delta sigma B J0 : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    (∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      ∀ t ∈ Icc e.1 e.2, 1 ≤ heightIndex (tentHeight p a H s t i) ∧
        ((heightIndex (tentHeight p a H s t i) : ℤ) : ℝ) ≤ J0) →
    ∀ Pred : Fin n → ℤ → ℤ → Prop,
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j, ∑' e : ℝ × ℝ,
        (if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
          (∃ t ∈ Icc e.1 e.2, Pred i (heightIndex (tentHeight p a H s t i))
            (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)) then (1 : ℝ≥0∞) else 0) ≤
      ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Pred i x.1 x.2 then
        ENNReal.ofReal (C * tentEta p / (heightUnit x.1) ^ 2) else 0 := by
  sorry

/-- (DB3) Small cells: `η/U² ≤ 4 k ell` for `U ≥ ½ √(η/(k ell))`; hence the bound of the scales/cells used.  Pure arithmetic for the index set:
`∑'_{x} [prefixCell H s J0 x ∧ Q x] ofReal(η/U_x²) ≤ ofReal (4 k ell) · #{x : prefixCell ∧ Q x}` whenever `Q x` forces `heightUnit x.1 ≥ ½ √(η/(k ell))`. -/
theorem small_cell_weight (η ell : ℝ) (k : ℝ) (hk : 0 < k) (hell : 0 < ell) (hη : 0 < η) (H s J0 : ℝ) (Q : ℤ × ℤ → Prop)
    (hQ : ∀ x, prefixCell H s J0 x → Q x → (1 / 2) * Real.sqrt (η / (k * ell)) ≤ heightUnit x.1) :
    (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q x then ENNReal.ofReal (η / (heightUnit x.1) ^ 2) else 0) ≤
      ENNReal.ofReal (4 * k * ell) * ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q x then (1 : ℝ≥0∞) else 0 := by
  sorry

/-- (DB4) Boundary cells: per scale `≤ 2 (3U/cl + 2) = 2(192/θ + 2)` cells have `longCellExtended ⊄ [0,Hs]` among those meeting the prefix, (`U` cancels), so
`∑_i ∑'_x [prefixCell ∧ cellBoundary] ≤ n (J0) C0` (`cellBoundary` iff `c·cl - 3U < 0` or `(c+1)cl + 3U > H s`; the cell index is within `3U/cl + 2` of `0` or `⌊Hs/cl⌋`). -/
theorem boundary_cell_count (H s J0 : ℝ) (hJ0 : 0 ≤ J0) :
    ∃ C0 : ℝ, 0 < C0 ∧ (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellBoundary H s x.1 x.2 then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (C0 * (J0 + 1)) := by
  sorry

/-- (DB5) Exterior force (Markov and overlap): `∑_i ∑'_x [prefixCell ∧ cellExterior i x] ≤ C J0 L (budgetE a s / H)`: each cell exceeding `L⁻¹` satisfies `1 ≤ L ∫_{E_x} ‖f_i‖/H²`,
the extended cells of one scale overlap at most `C0 = 7·64/θ + 2` times (`⌈6U/cl⌉ + 1`), and `∑_i ∫_0^{Hs} ‖f_i(u/H)‖/H² du = budgetE a s / H` (change of variables `u = H t`). -/
theorem exterior_cell_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s (J0 : ℝ), speedScale p H → s ∈ Icc 0 p.T → 0 ≤ J0 →
      (∑ i : Fin n, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellExterior p a H s i x.1 x.2 then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C * (J0 + 1) * logScale p.N * budgetE a s / H) := by
  sorry

/-- (DB6) The time integral of rapid observers: `∫_0^{Hs} ∑_i fastObsM a H u i du ≤ C J²` (`J = stressJReal`): `|W_il| > 1` means `|w| > H`; dyadic `B ≥ H`, `B/2 < |w| ≤ B`, radius `≤ R = 2^m ≥ 1`
(weight `(1+r)^{-3} ≤ R^{-3}` for `r > R/2`): `stress_line_fast` second conjunct (speed scale `B`) gives time-length `≤ C R B^{-1} ... J²`; sum over `R` and `B`
(geometric: `∑ R^{-3} R`, `∑ H/B`). Requires `stressJ < ⊤` (`stress_action_bound`). -/
theorem fastObs_time_integral (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s, speedScale p H → s ∈ Icc 0 p.T →
      (∫ u in Icc 0 (H * s), ∑ i, fastObsM a H u i) ≤ C * (stressJReal p a s) ^ 2 := by
  sorry

/-- (DB7) Rapid cells: `κ < (2 ell U/η) ∫_E fastObsM_i` and the overlap bound give
`∑_i ∑'_x [prefixCell ∧ cellRapid i x] · ofReal(η/U_x²) ≤ ofReal( C ell J0 ∫_{0}^{Hs} ∑_i fastObsM )` (Markov: `1 ≤ κ⁻¹ (2 ell U/η) ∫_E`; `(η/U²)(2 ell U/η) = 2 ell/U ≤ 2 ell` as `U ≥ 1`;
overlap constant; `∑_c ∫_{E_c} ≤ C0 ∫_{0}^{Hs}` since `E ⊆ [0,Hs]`). -/
theorem rapid_cell_weight (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s (J0 : ℝ), speedScale p H → s ∈ Icc 0 p.T → 0 ≤ J0 →
      (∑ i : Fin n, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2 then
        ENNReal.ofReal (tentEta p / (heightUnit x.1) ^ 2) else 0) ≤
      ENNReal.ofReal (C * (J0 + 1) * ell p H * ∫ u in Icc 0 (H * s), ∑ i, fastObsM a H u i) := by
  sorry

/-- (DB8) Acceleration clause: `∑_{i<j} ∑'_e [retained ∧ ∫_e (‖acc_i‖+‖acc_j‖) > 1] ≤ ∑ ∫ ... ≤ C/H (budgetB + k budgetE)` (`stress_chord_bound` first conjunct, `μ = 1` on `r ≤ 1`;
the excursions of one pair have disjoint interiors and `r ≤ ρ ≤ 1` on `e`; `retained_tsum_swap`-type exchange of `∑'` and `∫`). -/
theorem accel_clause_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖ then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C / H * (budgetB p a s + p.k * budgetE a s)) := by
  sorry

/-- (DB9) `budgetB`, `budgetE` against `J`: `budgetE ≤ extBound · k ≤ B k` (`budgetE_le` of StressRest), `budgetB ≤ C J²`, `k ≤ J` (`stress_action_bound`; `budgetB` from
`stress_three_budgets`/`stress_chord_bound`: check the library name for the `B`-budget bound), hence `budgetB + k budgetE ≤ C J²`. -/
theorem budgets_le_J_sq (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → ∀ s ∈ Icc 0 p.T,
      budgetE a s ≤ B * p.k ∧ budgetB p a s + p.k * budgetE a s ≤ C * (stressJReal p a s) ^ 2 := by
  sorry

/-- (DB10) Every retained deep excursion costs at most `C0` (`excursion_cost_le` of `FastProofs.lean`), so
`levelBudget select ≤ ofReal (ell C0) * #{(i,j,e) retained ∧ select}` (`ENNReal.tsum` of an indicator times a constant). -/
theorem levelBudget_le_count {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H s rho C0 : ℝ)
    (tests : FrameTests d) (select : Fin n → Fin n → ℝ × ℝ → Prop) (hC0 : 0 ≤ C0)
    (hcost : ∀ i j e, i < j → excursionDirection a H i j e + excursionAffine a P H tests i j e ≤ C0) :
    levelBudget p a P H s rho tests select ≤
      ENNReal.ofReal (ell p H * C0) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ select i j e then (1 : ℝ≥0∞) else 0) := by
  sorry

end PartD
end RepulsiveChaos.LongProofs
