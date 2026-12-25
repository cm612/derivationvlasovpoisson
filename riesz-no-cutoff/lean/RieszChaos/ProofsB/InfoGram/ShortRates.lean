module

public import RieszChaos.ProofsB.InfoGram.ShortAffinity
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Constant and summable affinity gains at the two short-time scales -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory
open scoped ENNReal Topology

/-- An error o(1) does not destroy a positive short-time affinity gap. -/
theorem infoGram_short_constant_gap {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    {c : ℝ} (hc : 0<c) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ N in atTop, (1+ρ N)*Real.exp (-c) ≤ 1-d := by
  let a := Real.exp (-c)
  have ha : a < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  let d := (1-a)/2
  have hd : 0<d := by dsimp [d]; linarith only [ha]
  have hlim : Tendsto (fun N=> (1+ρ N)*a) atTop (𝓝 a) := by
    simpa only [add_zero,one_mul] using ((tendsto_const_nhds (x := (1:ℝ))).add hρ).mul_const a
  have hgap : a<1-d := by dsimp [d]; linarith only [ha]
  exact ⟨d,hd,(hlim.eventually (gt_mem_nhds hgap)).mono fun _ h => h.le⟩

/-- For the upper obstruction it is enough to use a geometric majorant
of the quadratic information gain. The weights include the exact
Markov threshold 1/(j+1), so they are suitable for selection. -/
theorem infoGram_short_quadratic_weights {c : ℝ} (hc : 0<c) :
    ∃ b : ℕ → ℝ≥0∞, (∑' j, b j) ≠ ⊤ ∧ ∀ j : ℕ,
      ENNReal.ofReal (2*Real.exp (-(c*((j:ℝ)+1)^2))) ≤
        ENNReal.ofReal (1/((j:ℝ)+1))*b j := by
  let r := Real.exp (-c)
  have hr0 : 0<r := Real.exp_pos _
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  let g (j : ℕ) := 2*((j:ℝ)+1)*r^j
  have hgeom : Summable (fun j : ℕ => r^j) := summable_geometric_of_lt_one hr0.le hr1
  have hpoly : Summable (fun j : ℕ => (j:ℝ)*r^j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr1)
  have hg : Summable g := by
    have h := (hpoly.add hgeom).mul_left 2
    convert h using 1
    ext j
    dsimp [g]
    ring
  have hgn (j : ℕ) : 0≤g j := by dsimp [g]; positivity
  refine ⟨fun j=>ENNReal.ofReal (g j),?_ ,?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg hgn hg]
    exact ENNReal.ofReal_ne_top
  · intro j
    rw [← ENNReal.ofReal_mul (by positivity : 0≤(1:ℝ)/((j:ℝ)+1))]
    apply ENNReal.ofReal_le_ofReal
    have he : 1/((j:ℝ)+1)*g j = 2*r^j := by
      dsimp [g]
      field_simp
    rw [he,show r^j = Real.exp (-c*(j:ℝ)) by dsimp [r]; rw [← Real.exp_natCast_mul]; congr 1; ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    nlinarith only [show 0≤(j:ℝ) from Nat.cast_nonneg j,
      mul_nonneg hc.le (sq_nonneg (j:ℝ)),mul_nonneg hc.le (show 0≤(j:ℝ) from Nat.cast_nonneg j),hc.le]

end RieszChaos
