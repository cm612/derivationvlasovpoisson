module

public import RieszChaos.ProofsB.SignCore.Sgt4Defs

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- Independent-position increment at a fixed offset `t`: for configurations with
equal velocities the relative position is changed by at most `2 η δ` between the
two edge endpoints. -/
theorem sgt4a_indep_increment (D : CutTrial) (hf : SgcPath D.α D.T D.g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ Z : Config N, ∀ W : Config N,
    (∀ k, velocity (Z k) = velocity (W k)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ k, ‖position (Z k) - position (W k)‖ ≤ δ) →
    ∀ i j : Fin N, ∀ t ∈ Icc 0 (signH D.row N),
    ‖(position (independentPath D.flow.Φ s t (Z i)) - position (independentPath D.flow.Φ s t (Z j))) -
      (position (independentPath D.flow.Φ s t (W i)) - position (independentPath D.flow.Φ s t (W j))) -
      ((position (Z i) - position (W i)) - (position (Z j) - position (W j)))‖ ≤ 2 * η * δ := by
  have hrow := D.hrow
  obtain ⟨K, hK, hrem⟩ := cut_path_independent_remainder hf D.flow.characteristic hf.hT.le
  have he : (0:ℝ) < D.row.h := by
    generalize D.row = r at hrow ⊢
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH D.row N) atTop (𝓝 0) := by
    simpa only [signH,lengthScale,Function.comp_def] using
      (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH D.row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  filter_upwards [hlim'.eventually (Iic_mem_nhds (show 0 < η/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with N hlin hn
  have hlin' : K * signH D.row N ^ 2 ≤ η/2 := hlin
  intro s hs n hpos Z W hv δ hδ hd i j t ht
  have hone (k : Fin N) :
      ‖(position (independentPath D.flow.Φ s t (Z k)) - position (independentPath D.flow.Φ s t (W k))) -
        (position (Z k) - position (W k))‖ ≤ η/2 * δ := by
    have hr' := hrem s hs t ⟨ht.1, ht.2.trans (signH_le_one'' D.row hrow hn)⟩ (Z k) (W k)
    simp only [hv k, sub_self, norm_zero, mul_zero, smul_zero, add_zero, ← mul_assoc] at hr'
    have hbound : K * t ^ 2 ≤ η/2 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1 ht.2 2) hK).trans hlin'
    exact hr'.trans (mul_le_mul hbound (hd k) (norm_nonneg _) (by positivity))
  rw [show (position (independentPath D.flow.Φ s t (Z i)) - position (independentPath D.flow.Φ s t (Z j))) -
      (position (independentPath D.flow.Φ s t (W i)) - position (independentPath D.flow.Φ s t (W j))) -
      ((position (Z i) - position (W i)) - (position (Z j) - position (W j))) =
      ((position (independentPath D.flow.Φ s t (Z i)) - position (independentPath D.flow.Φ s t (W i))) -
        (position (Z i) - position (W i))) -
      ((position (independentPath D.flow.Φ s t (Z j)) - position (independentPath D.flow.Φ s t (W j))) -
        (position (Z j) - position (W j))) by abel]
  have H := (norm_sub_le _ _).trans (add_le_add (hone i) (hone j))
  nlinarith [mul_nonneg hη.le hδ]

end RieszChaos.ProofsB
