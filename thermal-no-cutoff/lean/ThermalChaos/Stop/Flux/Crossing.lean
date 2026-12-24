module

public import ThermalChaos.Stop.Shared.Crossing
public import ThermalChaos.Stop.Defs

/-! Gate E2b, block A.  Plan lemma `crossing_det` (deterministic part of A8a, TeX L638-651): a close encounter at
scale `b` (`closeEncounter`) forces, before its time `t`, relative speed `≥ b` inside the annulus `b ≤ r ≤ 2b`.
The work is `pair_crossing` (Stop/Shared/Crossing.lean); here only the initial condition `4q < r_ij(0)` of
`InitGood` (from `0 < stopTime`) and the pointwise comparison with `annulusSpeed` are added. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- One pair's contribution to the annulus speed: `|w_ij|` if `b ≤ r_ij ≤ 2b`, else `0`. -/
noncomputable def cr_ann_term (g : Geometry) {N : ℕ} (b : ℝ) (Y : Config g N) (i j : Fin N) : ℝ≥0∞ :=
  if b ≤ pairDist g (configPos Y) i j ∧ pairDist g (configPos Y) i j ≤ 2 * b then
    ENNReal.ofReal ‖(Y i).2 - (Y j).2‖ else 0

/-- Speed of the pairs inside the annulus `b ≤ r ≤ 2b` (plan name `annulusSpeed`). -/
noncomputable def annulusSpeed (g : Geometry) {N : ℕ} (b : ℝ) (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, cr_ann_term g b Y i j

theorem cr_ann_le (g : Geometry) {N : ℕ} (b : ℝ) (Y : Config g N) (i j : Fin N) (hij : i < j) :
    cr_ann_term g b Y i j ≤ annulusSpeed g b Y := by
  unfold annulusSpeed
  exact le_trans (Finset.single_le_sum (f := fun j => cr_ann_term g b Y i j) (fun _ _ => zero_le)
      (Finset.mem_Ioi.2 hij))
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i, cr_ann_term g b Y i j)
      (fun _ _ => zero_le) (Finset.mem_univ i))

/-- `crossing_det` (plan, A8a deterministic part): for `Z` in `closeEncounter` at scale `b ≤ q`, there is a time
`t ≤ T` with `t ≤ τ_M` at which the annulus speed integrates to at least `b` over `[0,t]`. -/
theorem crossing_det (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (M A T b : ℝ) (hb : 0 < b) (hbq : b ≤ q N) :
    ∀ Z ∈ closeEncounter g s a ρ M A T N b, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      ENNReal.ofReal b ≤ ∫⁻ u in Icc 0 t, annulusSpeed g b (liveFlow g s u Z) := by
  intro Z hZ
  obtain ⟨hpos, t, ht0, htT, hτt, hsurv, i, j, hij, hdist⟩ := hZ
  refine ⟨t, ht0, htT, hτt, ?_⟩
  have hinit : InitGood g a ρ M Z := by
    by_contra hnot
    have h0 : stopTime g s a ρ M A Z = 0 := by
      unfold stopTime
      rw [if_neg hnot]
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  have hq0 : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have h0 : 2 * b < pairDist g (configPos Z) i j := by
    have := hinit.2.2.2 i j hij.ne
    linarith
  have hcross := pair_crossing g hg s hN Z t b ht0 hb hsurv i j h0 hdist
  exact hcross.trans (lintegral_mono fun u => cr_ann_le g b (liveFlow g s u Z) i j hij)

end ThermalChaos.StopProofs
