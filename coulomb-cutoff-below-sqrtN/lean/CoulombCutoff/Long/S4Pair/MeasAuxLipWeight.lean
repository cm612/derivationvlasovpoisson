module

public import CoulombCutoff.Long.S4Pair.MeasAuxLipRel

/-!
# The weights `w_i` are locally Lipschitz (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_weight_locLip` (`MeasAuxAe`); realises no numbered statement.
`I`, `Z^*` are parametric integrals `∫ w(s) H(R_s) ds` over a fixed window with `H` smooth with
bounded derivative on balls (`r₀ > 0`, `ε > 0`) and `w` a bounded continuous weight; `H = I/(1+I)`
is `1`-Lipschitz in `I ≥ 0`; `w_i = χ(D₀⁻¹ ∑_{k≠i} (H + Z^*)_{ik})` with `χ` Lipschitz.

Main declarations: `lipOnSet_relIntegral`, `PairEnv.weight_locLip`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory Filter Topology

/-- Parametric integrals `∫_a^b w(s) H(R_s) ds` of a smooth function of the relative position are
Lipschitz on boxes. -/
theorem lipOnSet_relIntegral (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {T0 ρ a b : ℝ} (hT0 : 0 ≤ T0) (hρ : 0 ≤ ρ)
    (hab : a ≤ b) {w : ℝ → ℝ} (hwc : Continuous w) (hw1 : ∀ s ∈ Icc a b, |w s| ≤ 1)
    {H : Pos → ℝ} (hHc : Continuous H)
    (hH : ∀ ρ' : ℝ, LipOnSet (Metric.closedBall (0 : Pos) ρ') H) :
    LipOnSet (lipBox T0 ρ)
      (fun q : ℝ × Phase × Phase => ∫ s in a..b, w s * H (c.relPos q.1 s q.2.1 q.2.2)) := by
  have hS : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨M, B, hM0, hB, hM⟩ := relPos_box c hf hφ hT0 hS hρ
  obtain ⟨LH, hLH, hHL⟩ := hH (max B 0)
  have hsS : ∀ s ∈ Icc a b, s ∈ Icc (-max |a| |b|) (max |a| |b|) := fun s hs => by
    have h1 := le_max_left |a| |b|
    have h2 := le_max_right |a| |b|
    have := neg_abs_le a
    have := le_abs_self b
    have := abs_nonneg a
    refine ⟨by linarith [hs.1, neg_abs_le a], by linarith [hs.2, le_abs_self b]⟩
  refine LipOnSet.integral hab (L := LH * M) (mul_nonneg hLH hM0) ?_ ?_
  · intro s hs q hq q' hq'
    have hs' := hsS s hs
    have hmem : ∀ R : Pos, ‖R‖ ≤ B → R ∈ Metric.closedBall (0 : Pos) (max B 0) := fun R h => by
      rw [mem_closedBall_zero_iff]; exact h.trans (le_max_left _ _)
    have hk := hHL _ (hmem _ (hB q hq s hs')) _ (hmem _ (hB q' hq' s hs'))
    have hd := hM s hs' q hq q' hq'
    rw [Real.dist_eq]
    simp only [← mul_sub, abs_mul]
    rw [← Real.dist_eq]
    calc |w s| * dist (H (c.relPos q.1 s q.2.1 q.2.2)) (H (c.relPos q'.1 s q'.2.1 q'.2.2))
        ≤ 1 * (LH * dist (c.relPos q.1 s q.2.1 q.2.2) (c.relPos q'.1 s q'.2.1 q'.2.2)) :=
          mul_le_mul (hw1 s hs) hk dist_nonneg zero_le_one
      _ ≤ 1 * (LH * (M * dist q q')) := by gcongr
      _ = _ := by ring
  · intro q hq
    exact (hwc.mul (hHc.comp (relPos_continuous_s c hf hφ q.1 q.2.1 q.2.2))).intervalIntegrable _ _

/-! ### The weights -/

/-- The bounded box `|t| ≤ T₀`, `‖Z‖ ≤ ρ` of `ℝ × Config N`. -/
def lipCBox (N : ℕ) (T0 ρ : ℝ) : Set (ℝ × Config N) := {q | |q.1| ≤ T0 ∧ ‖q.2‖ ≤ ρ}

/-- The unit ball around `q₀` lies in a box of `ℝ × Config N`. -/
theorem ball_subset_lipCBox {N : ℕ} (q₀ : ℝ × Config N) :
    Metric.ball q₀ 1 ⊆ lipCBox N (|q₀.1| + 1) (‖q₀.2‖ + 1) := by
  intro q hq
  rw [Metric.mem_ball] at hq
  have h1 : |q.1 - q₀.1| ≤ dist q q₀ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist q.2 q₀.2 ≤ dist q q₀ := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  refine ⟨?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub q.1 q₀.1
    linarith
  · have := norm_le_norm_add_norm_sub' q.2 q₀.2
    rw [← dist_eq_norm] at this
    linarith

/-- Local Lipschitz continuity on `ℝ × Config N` from Lipschitz bounds on all boxes. -/
theorem locLip_of_cboxLip {N : ℕ} {F : ℝ × Config N → ℝ}
    (h : ∀ T0 ρ : ℝ, 0 ≤ T0 → 0 ≤ ρ → LipOnSet (lipCBox N T0 ρ) F) : LocallyLipschitz F := by
  intro q₀
  obtain ⟨L, hL, hLip⟩ := h (|q₀.1| + 1) (‖q₀.2‖ + 1) (by positivity) (by positivity)
  refine ⟨L.toNNReal, Metric.ball q₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ hL]
  exact hLip x (ball_subset_lipCBox q₀ hx) y (ball_subset_lipCBox q₀ hy)

/-- The projection `(t, Z) ↦ (t, Z i, Z k)` is `1`-Lipschitz and maps boxes to boxes. -/
theorem lipOnSet_projIK {N : ℕ} (i k : Fin N) (T0 ρ : ℝ) :
    LipOnSet (lipCBox N T0 ρ) (fun q : ℝ × Config N => (q.1, q.2 i, q.2 k)) ∧
      MapsTo (fun q : ℝ × Config N => (q.1, q.2 i, q.2 k)) (lipCBox N T0 ρ) (lipBox T0 ρ) := by
  refine ⟨⟨1, zero_le_one, fun q _ q' _ => ?_⟩, fun q hq => ⟨hq.1, ?_, ?_⟩⟩
  · rw [one_mul, Prod.dist_eq (x := q), Prod.dist_eq (x := (q.1, q.2 i, q.2 k))]
    simp only
    refine max_le (le_max_left _ _) (max_le ?_ ?_)
    · exact (dist_le_pi_dist q.2 q'.2 i).trans (le_max_right _ _)
    · exact (dist_le_pi_dist q.2 q'.2 k).trans (le_max_right _ _)
  · exact (norm_le_pi_norm q.2 i).trans hq.2
  · exact (norm_le_pi_norm q.2 k).trans hq.2

namespace PairEnv

/-- `e.ctx` and `e.sctx` have the same relative positions (same characteristics). -/
theorem ctx_relPos_eq (e : PairEnv) (t s : ℝ) (z z' : Phase) :
    e.ctx.relPos t s z z' = e.sctx.relPos t s z z' := rfl

/-- `I` is Lipschitz on boxes. -/
theorem Iint_lip (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ) (N : ℕ) (hτ : 0 < tauLong e.β e.κ N)
    (hr : r0Long e.β e.κ N ≠ 0) {T0 ρ : ℝ} (hT0 : 0 ≤ T0) (hρ : 0 ≤ ρ) :
    LipOnSet (lipBox T0 ρ) (fun q : ℝ × Phase × Phase => e.Iint N q.1 q.2.1 q.2.2) := by
  have hab : -(tauLong e.β e.κ N * Real.log N ^ 2) ≤ tauLong e.β e.κ N * Real.log N ^ 2 := by
    have : 0 ≤ tauLong e.β e.κ N * Real.log N ^ 2 := by positivity
    linarith
  have hwc : Continuous fun s : ℝ => Real.exp (-|s| / tauLong e.β e.κ N) := by fun_prop
  have hw1 : ∀ s ∈ Icc (-(tauLong e.β e.κ N * Real.log N ^ 2))
      (tauLong e.β e.κ N * Real.log N ^ 2), |Real.exp (-|s| / tauLong e.β e.κ N)| ≤ 1 := by
    intro s _
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ |s| / tauLong e.β e.κ N := by positivity
    rw [neg_div]; linarith
  have := lipOnSet_relIntegral e.sctx hf hφ hT0 hρ hab hwc hw1
    (H := fun R : Pos => r0Long e.β e.κ N ^ 2 / (r0Long e.β e.κ N ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ))
    (contDiff_invCube hr).continuous (fun ρ' => lipOnSet_invCube hr ρ')
  simpa only [PairEnv.Iint, ctx_relPos_eq, mul_div_assoc] using this

/-- `I ≥ 0`. -/
theorem Iint_nonneg (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase)
    (hτ : 0 < tauLong e.β e.κ N) : 0 ≤ e.Iint N t z z' := by
  unfold PairEnv.Iint
  have h0 : 0 ≤ tauLong e.β e.κ N * Real.log N ^ 2 := by positivity
  refine intervalIntegral.integral_nonneg (by linarith) fun s _ => ?_
  positivity

/-- `H = I/(1 + I)` is Lipschitz on boxes. -/
theorem Hvis_lip (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ) (N : ℕ) (hτ : 0 < tauLong e.β e.κ N)
    (hr : r0Long e.β e.κ N ≠ 0) {T0 ρ : ℝ} (hT0 : 0 ≤ T0) (hρ : 0 ≤ ρ) :
    LipOnSet (lipBox T0 ρ) (fun q : ℝ × Phase × Phase => e.Hvis N q.1 q.2.1 q.2.2) :=
  (e.Iint_lip hf hφ N hτ hr hT0 hρ).div_one_add fun _ _ => e.Iint_nonneg N _ _ _ hτ

/-- `Z^*` is Lipschitz on boxes. -/
theorem Zstar_lip (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ) (N : ℕ) (hm : 0 < mLong e.β e.κ N)
    (hε : cutoffScale e.β N ≠ 0) {T0 ρ : ℝ} (hT0 : 0 ≤ T0) (hρ : 0 ≤ ρ) :
    LipOnSet (lipBox T0 ρ) (fun q : ℝ × Phase × Phase => e.Zstar N q.1 q.2.1 q.2.2) := by
  have hab : -(mLong e.β e.κ N * Real.log N ^ 2) ≤ mLong e.β e.κ N * Real.log N ^ 2 := by
    have : 0 ≤ mLong e.β e.κ N * Real.log N ^ 2 := by positivity
    linarith
  have hwc : Continuous fun s : ℝ => Real.exp (-|s| / mLong e.β e.κ N) := by fun_prop
  have hw1 : ∀ s ∈ Icc (-(mLong e.β e.κ N * Real.log N ^ 2))
      (mLong e.β e.κ N * Real.log N ^ 2), |Real.exp (-|s| / mLong e.β e.κ N)| ≤ 1 := by
    intro s _
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ |s| / mLong e.β e.κ N := by positivity
    rw [neg_div]; linarith
  have := lipOnSet_relIntegral e.sctx hf hφ hT0 hρ hab hwc hw1
    (H := fun R : Pos => (cutoffScale e.β N ^ 2 + ‖R‖ ^ 2)⁻¹)
    (contDiff_invSq hε).continuous (fun ρ' => lipOnSet_invSq hε ρ')
  have h2 := this.const_smul ((N : ℝ) * mLong e.β e.κ N * AStarLong e.β e.κ N)⁻¹
  simpa only [PairEnv.Zstar, ctx_relPos_eq, smul_eq_mul] using h2

/-- `w_i` is Lipschitz on boxes of `ℝ × Config N`. -/
theorem weight_lip (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ) (hχ : IsCutoffProfile e.χ) (N : ℕ)
    (hτ : 0 < tauLong e.β e.κ N) (hr : r0Long e.β e.κ N ≠ 0) (hm : 0 < mLong e.β e.κ N)
    (hε : cutoffScale e.β N ≠ 0) (i : Fin N) {T0 ρ : ℝ} (hT0 : 0 ≤ T0) (hρ : 0 ≤ ρ) :
    LipOnSet (lipCBox N T0 ρ) (fun q : ℝ × Config N => e.weight N q.1 q.2 i) := by
  have hrow : LipOnSet (lipCBox N T0 ρ) (fun q : ℝ × Config N => e.rowS N q.1 q.2 i) := by
    unfold PairEnv.rowS
    refine LipOnSet.sum _ fun k _ => ?_
    obtain ⟨hp1, hp2⟩ := lipOnSet_projIK i k T0 ρ
    have hg := (e.Hvis_lip hf hφ N hτ hr hT0 hρ).add (e.Zstar_lip hf hφ N hm hε hT0 hρ)
    have hc := LipOnSet.comp (S := lipCBox N T0 ρ)
      (g := fun q : ℝ × Phase × Phase => e.Hvis N q.1 q.2.1 q.2.2 + e.Zstar N q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × Config N => (q.1, q.2 i, q.2 k)) hg hp1 hp2
    exact hc
  obtain ⟨L, hL, hχL⟩ := hχ.exists_lipschitz
  have hχ' : LipOnSet (univ : Set ℝ) e.χ :=
    ⟨L, hL, fun x _ y _ => by simpa [Real.dist_eq] using hχL x y⟩
  have h1 := hrow.const_smul (D0Long e.κ N)⁻¹
  exact hχ'.comp (by simpa only [smul_eq_mul] using h1) (fun _ _ => mem_univ _)

end PairEnv

end CoulombCutoff
