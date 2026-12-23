module

public import RepulsiveChaos.Infra.Convex.AtomicMass

/-! Construct the supporting potential from the minimizing offsets, and
remove the strict positivity and distinctness assumptions by collecting
the masses of repeated sites. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def atomicPotential {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ)
    (x : Space d) : ℝ :=
  sSup ((fun v => inner ℝ x v - siteMax z b v) '' Metric.closedBall (0 : Space d) 1)

private theorem atomicPotential_lower {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ)
    (x v : Space d) (hv : v ∈ Metric.closedBall 0 1) :
    inner ℝ x v - siteMax z b v ≤ atomicPotential z b x := by
  exact le_csSup ((isCompact_closedBall _ _).bddAbove_image
    (((continuous_const (y := x)).inner continuous_id).sub (siteMax_continuous z b)).continuousOn)
    ⟨v,hv,rfl⟩

private theorem atomicPotential_upper {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ)
    (x : Space d) {s : ℝ} (hs : ∀ v ∈ Metric.closedBall (0 : Space d) 1, inner ℝ x v - siteMax z b v ≤ s) :
    atomicPotential z b x ≤ s := by
  apply csSup_le
  · exact ⟨_,0, Metric.mem_closedBall_self zero_le_one,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact hs v hv

private theorem atomicPotential_convexLip {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ) :
    ConvexLip (atomicPotential z b) := by
  constructor
  · refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    apply atomicPotential_upper
    intro v hv
    have h₁ := mul_le_mul_of_nonneg_left (atomicPotential_lower z b x v hv) ha
    have h₂ := mul_le_mul_of_nonneg_left (atomicPotential_lower z b y v hv) hc
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun e : ℝ => e * siteMax z b v) hac]
  · apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    have h (x y : Space d) : atomicPotential z b x ≤ atomicPotential z b y + ‖x-y‖ := by
      apply atomicPotential_upper
      intro v hv
      have hnorm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hu := abs_real_inner_le_norm (x-y) v
      rw [inner_sub_left] at hu
      linarith [(abs_le.mp hu).2, mul_le_mul_of_nonneg_left hnorm (norm_nonneg (x-y)),
        atomicPotential_lower z b y v hv]
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h y x, norm_sub_rev x y], by linarith [h x y]⟩

private theorem support_of_cell {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ) (i : Fin n) :
    winningCell z b i ⊆ supportSlopes (atomicPotential z b) (z i) := by
  intro v ⟨hv,hwin⟩
  have hMax : siteMax z b v = inner ℝ (z i) v - b i :=
    (siteMax_le z b v hwin).antisymm (score_le_siteMax _ _ _ _)
  have hvalue : atomicPotential z b (z i) = b i := by
    refine (atomicPotential_upper _ _ _ (fun w _ => by linarith [score_le_siteMax z b w i])).antisymm ?_
    linarith [atomicPotential_lower z b (z i) v hv, hMax]
  intro y
  rw [hvalue, show inner ℝ v (y-z i) = inner ℝ (y-z i) v from (real_inner_comm _ _), inner_sub_left]
  linarith [atomicPotential_lower z b y v hv, hMax]

private theorem atomic_support_volume_distinct {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (hz : Function.Injective z) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hm : ∑ i, a i = 1) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧
      ∀ i, ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
        volume (supportSlopes φ (z i)) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨b,hb⟩ := atomicDual_minimizer hd hn z a ha hm
  refine ⟨atomicPotential z b, atomicPotential_convexLip _ _, fun i => ?_⟩
  rw [← winningCell_mass hd hn z hz a b ha hm hb i]
  exact measure_mono (support_of_cell _ _ _)

private theorem sum_fiber_pos {d n : ℕ} (z : Fin n → Space d) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hm : ∑ i, a i = 1) :
    let J := Finset.univ.filter (fun i => 0 < a i)
    let S := J.image z
    let w (x : Space d) := ∑ i ∈ J with z i = x, a i
    (∀ x ∈ S, 0 < w x) ∧ (∑ x ∈ S, w x) = 1 ∧
      (∀ i, 0 < a i → z i ∈ S ∧ a i ≤ w (z i)) := by
  classical
  dsimp only
  let J := Finset.univ.filter (fun i => 0 < a i)
  let S := J.image z
  let w (x : Space d) := ∑ i ∈ J with z i = x, a i
  change (∀ x ∈ S, 0 < w x) ∧ (∑ x ∈ S, w x) = 1 ∧
    (∀ i, 0 < a i → z i ∈ S ∧ a i ≤ w (z i))
  have hi (i : Fin n) (hi : i ∈ J) : a i ≤ w (z i) :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_filter.2 ⟨hi,rfl⟩)
  refine ⟨?_, ?_, fun i hi' => ?_⟩
  · rintro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hi').2 |>.trans_le (hi i hi')
  · calc
      (∑ x ∈ S, w x) = ∑ i ∈ J, a i :=
        Finset.sum_fiberwise_of_maps_to (fun i hi' => Finset.mem_image_of_mem z hi') _
      _ = ∑ i, a i := by
        dsimp [J]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun i _ => by
          by_cases h : 0 < a i
          · rw [if_pos h]
          · rw [if_neg h, le_antisymm (le_of_not_gt h) (ha i)])
      _ = _ := hm
  · have h : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _,hi'⟩
    exact ⟨Finset.mem_image_of_mem z h, hi i h⟩

/-- X1 for all finite weighted input lists, allowing zero weights and repeated sites. -/
theorem atomic_support_volume {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = 1) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧
      ∀ i, ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
        volume (supportSlopes φ (z i)) := by
  classical
  let J := Finset.univ.filter (fun i => 0 < a i)
  let S := J.image z
  let w (x : Space d) := ∑ i ∈ J with z i = x, a i
  obtain ⟨hw,hsum,hi⟩ := sum_fiber_pos z a ha hm
  change (∀ x ∈ S, 0 < w x) at hw
  change (∑ x ∈ S, w x) = 1 at hsum
  change (∀ i, 0 < a i → z i ∈ S ∧ a i ≤ w (z i)) at hi
  let m := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  have hS : S.Nonempty := by
    by_contra! hc
    rw [hc, Finset.sum_empty] at hsum
    norm_num at hsum
  have hm₁ : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨⟨hS.choose,hS.choose_spec⟩⟩
  have he : (∑ i : Fin m, w (e i)) = 1 := by
    calc
      _ = ∑ x : ↥S, w x := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ x ∈ S, w x := Finset.sum_attach _ _
      _ = _ := hsum
  obtain ⟨φ,hφ,hφw⟩ := atomic_support_volume_distinct hd hm₁ (fun i => (e i : Space d))
    (Subtype.val_injective.comp e.injective) (fun i => w (e i)) (fun i => hw _ (e i).property) he
  refine ⟨φ,hφ,fun i => ?_⟩
  by_cases ha' : 0 < a i
  · obtain ⟨hiS,hiw⟩ := hi i ha'
    let j := e.symm ⟨z i,hiS⟩
    have hzj : (e j : Space d) = z i := by simp [j]
    have h := hφw j
    change ENNReal.ofReal (w (e j)) * _ ≤ volume (supportSlopes φ (e j)) at h
    rw [hzj] at h
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hiw) zero_le).trans h
  · rw [le_antisymm (le_of_not_gt ha') (ha i), ENNReal.ofReal_zero, zero_mul]
    exact bot_le

end RepulsiveChaos.ConvexProof
