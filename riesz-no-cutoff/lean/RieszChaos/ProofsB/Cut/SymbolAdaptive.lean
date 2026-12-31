module

public import RieszChaos.ProofsB.Cut.SymbolRadius
public import RieszChaos.ProofsB.Cut.SymbolMidTrim

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory

def cut_symbol_slow (T : ℝ) (a : ℝ → Phase → Pos) (χ : ℝ → ℝ) (R : ℕ → ℝ) : Prop :=
  (∀ N : ℕ, 1 ≤ R N) ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a t) z‖ ≤ (N:ℝ)^ε

theorem cut_symbol_radius_comparison {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ R : ℕ → ℝ, cut_symbol_slow T a χ R ∧ ∃ A ≥ 0,
      ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      [IsProbabilityMeasure (vlasovMeasure f t)] → ∀ q ∈ cut_coul_midpoint_window,
      let r := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ (R N) a
      let c := mthree_truncated_symbol χ ((N:ℝ)^(1:ℝ)) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q T f c χ r t) Z -
        pairKernelAverage (cut_mid_Q T f b χ r t) Z
      Integrable L (productLaw f t N) ∧ configL1Norm f t L ≤ A := by
  obtain ⟨R,hR,hJ,hT⟩ := cut_symbol_radius hf ha hχ
  obtain ⟨N₀,H⟩ := eventually_atTop.1 (hT 0)
  obtain ⟨C,hC,HC⟩ := cut_symbol_tail_pair hf ha hχ (show (0:ℝ) < 1 by norm_num) 0
  let V (N : ℕ) := if N₀ ≤ N then R N else max 1 (N:ℝ)
  refine ⟨V,⟨fun N => ?_,?_⟩,1+C,by positivity,?_⟩
  · unfold V
    split
    · exact hR _
    · exact le_max_left _ _
  · intro n ε hε
    filter_upwards [hJ n ε hε,eventually_ge_atTop N₀] with N h hn
    simpa only [V,ite_eq_left hn] using h
  intro N hN t ht hμ q hq r b c L
  by_cases hn : N₀ ≤ N
  · have hV : V N = R N := if_pos hn
    obtain ⟨hi,hb⟩ := H N hn t ht q hq
    obtain ⟨hj,hc⟩ := HC N hN t ht q hq
    rw [neg_zero,Real.rpow_zero] at hb
    rw [neg_zero,Real.rpow_zero,mul_one] at hc
    let F (a : ℝ → Phase → Pos) := fun Z : Config N => pairKernelAverage (cut_mid_Q T f a χ r t) Z
    have he : L = fun Z => (F a Z - F b Z) + (-(F a Z - F c Z)) := by
      funext Z
      dsimp [L,F]
      ring
    rw [he]
    have hb' : configL1Norm f t (fun Z => F a Z - F b Z) ≤ 1 := by
      unfold b
      rw [hV]
      exact hb
    have hi' : Integrable (fun Z => F a Z - F b Z) (productLaw f t N) := by
      unfold b
      rw [hV]
      exact hi
    refine ⟨hi'.add hj.neg,(cut_coul_first_add hi' hj.neg).trans (add_le_add hb' ?_)⟩
    simp only [configL1Norm,Pi.neg_apply,abs_neg]
    exact hc
  · have hV : V N = (N:ℝ)^(1:ℝ) := by
      simp [V,hn,max_eq_right (show (1:ℝ) ≤ N by exact_mod_cast hN)]
    simp only [L,b,hV,c,sub_self]
    exact ⟨integrable_zero _ _ _,by simp [configL1Norm]; positivity⟩

end RieszChaos.ProofsB
