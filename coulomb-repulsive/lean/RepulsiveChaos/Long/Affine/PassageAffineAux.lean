module
public import RepulsiveChaos.Long.Affine.PassageFrame
public import RepulsiveChaos.Long.Affine.ChiPassage
public import RepulsiveChaos.Long.Affine.SlopeSwitch
public import RepulsiveChaos.Long.Affine.GapGroup
public import RepulsiveChaos.Long.Affine.Gap
public import RepulsiveChaos.Long.Affine.Sums
public import RepulsiveChaos.Long.Affine.Price
public import RepulsiveChaos.Long.Affine.Kappa
public import RepulsiveChaos.Fast.Metric.MarkedBall

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) The barycentre of a group lies in the metric ball of its frame (the ball conjunct of
`group_gap_bound`, proved here to keep this file independent of `Long/Affine.lean`). -/
theorem groupBary_ball (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
      groupBary p a P H s c fam K b ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  obtain ⟨N1, hG1⟩ := groupObservation_facts D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨max Nm N1, ?_⟩
  intro n d p a hfix hN full P H s rho hLD fam hfam hobs K hK b hb
  have hNm : Nm ≤ p.N := le_trans (le_max_left _ _) hN
  have hN1 : N1 ≤ p.N := le_trans (le_max_right _ _) hN
  obtain ⟨hprob, hintZ⟩ := hG1 p a hfix hN1 full P H s rho hLD fam hfam hobs K hK b
  haveI := hprob
  obtain ⟨hsd, -, hH, hs, -, -⟩ := hLD
  have hball := hmark p a hfix.1 hNm hsd P H s hH hs b hb
  have hae := groupObservation_ae_ball p a P H s c fam K b hsd (speedScale_pos hH) hs hprob hball
  unfold groupBary
  exact integral_mem_closedBall (groupObservation p a H s c fam K) (fun z => frameZ a P H z.1 b z.2)
    hintZ (frameCenter a P H b) (metricRadius p) hae

/-- (PB4 helper) A centre's own time is a tent time of its group, at its anchor. -/
theorem mem_tent_of {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (q : Fin fam.count) (i : Fin n) (t : ℝ) (ha : (fam.centre q).anchor = i)
    (ht : t ∈ centreTimes (fam.centre q)) :
    (i, t) ∈ groupTentPoints p a H s fam (centreKey p a H s (fam.centre q)) := by
  unfold groupTentPoints
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · unfold groupCentres
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_image]
    exact ⟨t, ht, by simp [ha]⟩

/-- (PB4 helper) The labels of a centre belong to the labels of its group. -/
theorem label_mem_group {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (q : Fin fam.count) (l : Fin n) (hl : l = (fam.centre q).anchor ∨ l = (fam.centre q).companion) :
    l ∈ groupLabels p a H s fam (centreKey p a H s (fam.centre q)) := by
  unfold groupLabels
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · unfold groupCentres
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · rcases hl with h | h <;> simp [h]

/-- (PB4 helper) Sum over the centres of a passage (as a filter) is the sum over the chain indices. -/
theorem sum_filter_passage {n : ℕ} (fam : CentreFamily n) (i j : Fin n) (e : ℝ × ℝ) (m : ℕ)
    (seq : Fin m → Fin fam.count) (hinj : Function.Injective seq)
    (hcover : ∀ q, samePassage (fam.centre q) i j e ↔ ∃ r, seq r = q)
    (hsp : ∀ r : Fin m, samePassage (fam.centre (seq r)) i j e) (F : Fin fam.count → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), F q =
      ∑ r : Fin m, F (seq r) := by
  symm
  apply Finset.sum_bij (fun r _ => seq r)
  · intro r _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp r⟩
  · intro a1 _ a2 _ h
    exact hinj h
  · intro q hq
    obtain ⟨r, hr⟩ := (hcover q).1 (Finset.mem_filter.1 hq).2
    exact ⟨r, Finset.mem_univ _, hr⟩
  · intro r _
    rfl

/-- (PB4 helper) A centre's time lies in its `centreTimes`. -/
theorem time_mem_centreTimes {n : ℕ} (z : LongCentre n) : z.time ∈ centreTimes z := by
  unfold centreTimes
  cases z.previous <;> simp

/-- (PB4 helper) A centre's previous time lies in its `centreTimes`. -/
theorem prev_mem_centreTimes {n : ℕ} (z : LongCentre n) (t : ℝ) (h : z.previous = some t) :
    t ∈ centreTimes z := by
  unfold centreTimes
  simp [h]

/-- (PB4 helper) The angle cost is nonnegative (integral of the nonnegative `crossNorm`). -/
theorem angleCost_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (H s c : ℝ) (z : LongCentre n) :
    0 ≤ angleCost p a H s c z := by
  unfold angleCost
  exact integral_nonneg (fun v => integral_nonneg (fun w => by
    unfold crossNorm; exact Real.sqrt_nonneg _))

/-- (PB4 helper) The shift sum over a passage of `m ≥ 1` chain indices. -/
theorem sum_shift_pos (y : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, (y t + y (t - 1)) ≤ 3 * ∑ t ∈ Finset.range m, y t := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact sum_shift_le y hy k


/-- (PB4 helper) Endpoint weight: the minimal frame weight times an endpoint label cost is bounded by the
group weight of the endpoint centre. -/
theorem endpoint_weight_le {mn e G C7 LA7 LA U gi gj : ℝ} (hmn : mn ≤ e * G) (hmn0 : 0 ≤ mn)
    (he : 0 ≤ e) (hG : 0 ≤ G) (hC : 0 ≤ C7) (hLA7 : 0 ≤ LA7) (hL : LA7 ≤ LA) (hU : 0 ≤ U)
    (hgi : 0 ≤ gi) (hgj : 0 ≤ gj) :
    mn * (C7 * LA7 * U * gi + C7 * LA7 * U * gj) ≤ e * C7 * LA * (G * (U * (gi + gj))) := by
  have h1 : 0 ≤ C7 * LA7 * U := mul_nonneg (mul_nonneg hC hLA7) hU
  have hX : 0 ≤ C7 * LA7 * U * gi + C7 * LA7 * U * gj :=
    add_nonneg (mul_nonneg h1 hgi) (mul_nonneg h1 hgj)
  have hQ : 0 ≤ G * (U * (gi + gj)) := mul_nonneg hG (mul_nonneg hU (add_nonneg hgi hgj))
  calc mn * (C7 * LA7 * U * gi + C7 * LA7 * U * gj)
      ≤ e * G * (C7 * LA7 * U * gi + C7 * LA7 * U * gj) := mul_le_mul_of_nonneg_right hmn hX
    _ = (e * C7 * LA7) * (G * (U * (gi + gj))) := by ring
    _ ≤ (e * C7 * LA) * (G * (U * (gi + gj))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (mul_nonneg he hC)) hQ
    _ = e * C7 * LA * (G * (U * (gi + gj))) := rfl

/-- (PB4 helper) Link weight: the minimal frame weight times a slope-switch cost on one link. -/
theorem link_weight_le {mn e G C2 LA2 LA U gi gj a : ℝ} (hmn : mn ≤ e * G) (hmn0 : 0 ≤ mn)
    (he : 0 ≤ e) (hG : 0 ≤ G) (hC2 : 0 ≤ C2) (hLA2 : 0 ≤ LA2) (hL : LA2 ≤ LA) (hU : 0 ≤ U)
    (hgi : 0 ≤ gi) (hgj : 0 ≤ gj) (ha : a = U * gi) :
    mn * (C2 * LA2 * (3 * a)) ≤ 3 * e * C2 * LA * (G * (U * (gi + gj))) := by
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hU hgi
  have hQ : 0 ≤ G * (U * (gi + gj)) := mul_nonneg hG (mul_nonneg hU (add_nonneg hgi hgj))
  have hGa : G * a ≤ G * (U * (gi + gj)) := by
    rw [ha]
    apply mul_le_mul_of_nonneg_left _ hG
    exact mul_le_mul_of_nonneg_left (by linarith) hU
  have h3e : 0 ≤ 3 * e * C2 := mul_nonneg (mul_nonneg (by norm_num) he) hC2
  have hLA : 0 ≤ LA := le_trans hLA2 hL
  calc mn * (C2 * LA2 * (3 * a)) = (3 * C2 * LA2) * (mn * a) := by ring
    _ ≤ (3 * C2 * LA2) * (e * G * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn ha0)
          (mul_nonneg (mul_nonneg (by norm_num) hC2) hLA2)
    _ = (3 * e * C2 * LA2) * (G * a) := by ring
    _ ≤ (3 * e * C2 * LA) * (G * a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL h3e) (mul_nonneg hG ha0)
    _ ≤ (3 * e * C2 * LA) * (G * (U * (gi + gj))) :=
        mul_le_mul_of_nonneg_left hGa (mul_nonneg h3e hLA)

/-- (PB4 helper) Index of the chain: `k` clamped to `0,…,m-1`. -/
def chainIdx (m : ℕ) (hm : 0 < m) (k : ℕ) : Fin m := ⟨min k (m - 1), by omega⟩

theorem chainIdx_of_val {m : ℕ} (hm : 0 < m) (r : Fin m) : chainIdx m hm r.val = r := by
  apply Fin.ext
  show min r.val (m - 1) = r.val
  have := r.isLt
  omega

/-- (PB4 helper) The weight of one centre of a passage (group weight times the two label costs). -/
noncomputable def passageWeight {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) : ℝ :=
  groupChi p a H s fam K b *
    (heightUnit K.scale * (groupLabelCost p a P H s fam K b φ i + groupLabelCost p a P H s fam K b φ j))

/-- (PB4 helper) One link of the chain, weighted by a minimal frame weight. -/
theorem link_term_le {mn e G1 G2 Y1 Y2 X : ℝ} (hmn1 : mn ≤ e * G1) (hmn2 : mn ≤ e * G2)
    (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2) (hX : 0 ≤ X) :
    mn * (X * (Y1 + Y2)) ≤ X * (e * (G1 * Y1) + e * (G2 * Y2)) := by
  have h1 := mul_le_mul_of_nonneg_right hmn1 hY1
  have h2 := mul_le_mul_of_nonneg_right hmn2 hY2
  have h3 : mn * (Y1 + Y2) ≤ e * (G1 * Y1) + e * (G2 * Y2) := by
    rw [mul_add]; linarith [h1, h2, mul_assoc e G1 Y1, mul_assoc e G2 Y2]
  calc mn * (X * (Y1 + Y2)) = X * (mn * (Y1 + Y2)) := by ring
    _ ≤ X * (e * (G1 * Y1) + e * (G2 * Y2)) := mul_le_mul_of_nonneg_left h3 hX

/-- (PB4 helper) Two distinct indices of a finite sum with nonnegative terms. -/
theorem two_endpoints_le_sum {m : ℕ} (hm : 0 < m) (h2 : 2 ≤ m) (f : Fin m → ℝ) (hf : ∀ r, 0 ≤ f r)
    (r0 rl : Fin m) (hne : r0 ≠ rl) : f r0 + f rl ≤ ∑ r, f r := by
  rw [← Finset.sum_pair hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hf r)

theorem chainIdx_val_of_lt {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k < m) : (chainIdx m hm k).val = k := by
  show min k (m - 1) = k
  omega

/-- (PB4 helper) Per-frame combination of the endpoint, link and angle estimates. -/
theorem frame_combine {mn T S Ang a1 a2 a3 a4 PA PB W e C7 C2 LA : ℝ}
    (hmn : 0 ≤ mn) (hT : T ≤ 4 * (a1 + a2) + 4 * (a3 + a4) + S + Ang)
    (hE0 : mn * (a1 + a2) ≤ e * C7 * LA * PA) (hE1 : mn * (a3 + a4) ≤ e * C7 * LA * PB)
    (hLink : mn * S ≤ 3 * e * C2 * LA * W) (hsum : PA + PB ≤ W)
    (hLA : 0 ≤ LA) (he : 0 ≤ e) (hC7 : 0 ≤ C7) :
    mn * T ≤ (4 * e * C7 + 3 * e * C2) * LA * W + mn * Ang := by
  have h1 : mn * T ≤ mn * (4 * (a1 + a2) + 4 * (a3 + a4) + S + Ang) :=
    mul_le_mul_of_nonneg_left hT hmn
  have h2 : mn * (4 * (a1 + a2) + 4 * (a3 + a4) + S + Ang)
      = 4 * (mn * (a1 + a2)) + 4 * (mn * (a3 + a4)) + mn * S + mn * Ang := by ring
  have h3 : e * C7 * LA * PA + e * C7 * LA * PB ≤ e * C7 * LA * W := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg he hC7) hLA)
  have h4 : (4 * e * C7 + 3 * e * C2) * LA * W = 4 * (e * C7 * LA * W) + 3 * (e * C2 * LA * W) := by ring
  have h5 : 3 * e * C2 * LA * W = 3 * (e * C2 * LA * W) := by ring
  rw [h4]
  linarith

end RepulsiveChaos
