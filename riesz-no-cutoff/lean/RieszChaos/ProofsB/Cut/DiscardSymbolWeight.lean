module

public import RieszChaos.ProofsB.Cut.RepSymPath
public import RieszChaos.ProofsB.Cut.RepSymMark

@[expose] public section
namespace RieszChaos.ProofsB

open Set RieszChaos.Proofs

/-- A polynomial symbol has a product weight for its difference and for
its local Lipschitz constant. The same mark exponent can be used in both. -/
theorem cut_discard_symbol_weight {T : ℝ} {b : ℝ → Phase → Pos}
    (hb : UniformPolynomialSymbolBounds T b) :
    ∃ k : ℕ, ∃ M S : ℝ, 0 ≤ M ∧ 0 ≤ S ∧
      ∀ s ∈ profileTimeInterval T, ∀ z w : Phase,
      ‖b s z‖ ≤ M * japaneseBracket z ^ k ∧
      ‖b s z - b s w‖ ≤ 2*M * japaneseBracket z ^ k * japaneseBracket w ^ k ∧
      ‖b s z - b s w‖ ≤ S * japaneseBracket z ^ k * japaneseBracket w ^ k *
        (‖position z-position w‖ + ‖velocity z-velocity w‖) := by
  obtain ⟨k₀,M,hM,h₀⟩ := hb.bound 0
  obtain ⟨k₁,S,hS,h₁⟩ := hb.bound 1
  let k := max k₀ k₁
  refine ⟨k,M,S * (5:ℝ)^k,hM,by positivity,?_⟩
  intro s hs z w
  let g := fun y : Phase => japaneseBracket y ^ k
  have hgn (y : Phase) : 1 ≤ g y := one_le_pow₀ (pr_jb_one_le y)
  have hgp (y : Phase) : 0 ≤ g y := zero_le_one.trans (hgn y)
  have hValue (y : Phase) : ‖b s y‖ ≤ M * g y := by
    have hu := h₀ s hs y
    rw [norm_iteratedFDeriv_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (pr_jb_one_le y) (le_max_left _ _)) hM)
  have hDeriv (y : Phase) : ‖fderiv ℝ (b s) y‖ ≤ S * g y := by
    rw [← norm_iteratedFDeriv_one]
    exact (h₁ s hs y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (pr_jb_one_le y) (le_max_right _ _)) hS)
  refine ⟨hValue z, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ((add_le_add (hValue z) (hValue w)).trans ?_)
    have hz : g z ≤ g z * g w := le_mul_of_one_le_right (hgp z) (hgn w)
    have hw : g w ≤ g z * g w := le_mul_of_one_le_left (hgp w) (hgn z)
    calc
      _ ≤ M * (g z * g w) + M * (g z * g w) :=
        add_le_add (mul_le_mul_of_nonneg_left hz hM) (mul_le_mul_of_nonneg_left hw hM)
      _ = _ := by dsimp [g]; ring
  · let r := ‖z‖ + ‖w‖
    let Z := japaneseBracket z
    let W := japaneseBracket w
    have hZ : 1 ≤ Z := pr_jb_one_le z
    have hW : 1 ≤ W := pr_jb_one_le w
    have hnorm (y : Phase) : ‖y‖ ≤ japaneseBracket y := by
      rw [Prod.norm_def]
      exact max_le (cut_repeat_sym_bracket_components y).1 (cut_repeat_sym_bracket_components y).2
    have hr : r ≤ 2 * (Z*W) := by
      have hz : Z ≤ Z*W := le_mul_of_one_le_right (by positivity) hW
      have hw : W ≤ Z*W := le_mul_of_one_le_left (by positivity) hZ
      dsimp [r]
      linarith [hnorm z,hnorm w]
    have hz : z ∈ Metric.closedBall (0 : Phase) r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      dsimp [r]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hw : w ∈ Metric.closedBall (0 : Phase) r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      dsimp [r]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have hy (y : Phase) (hy : y ∈ Metric.closedBall (0 : Phase) r) :
        japaneseBracket y ≤ 5 * (Z*W) := by
      have hy' : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
      have hn : japaneseBracket y ≤ 1 + 2*‖y‖ := by
        rw [← sq_le_sq₀ (japaneseBracket_pos y).le (by positivity), japaneseBracket_sq]
        change 1 + (‖y.1‖^2 + ‖y.2‖^2) ≤ (1+2*‖y‖)^2
        have h1 := pow_le_pow_left₀ (norm_nonneg y.1) (norm_fst_le y) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg y.2) (norm_snd_le y) 2
        nlinarith [norm_nonneg y]
      have hZW : 1 ≤ Z*W := one_le_mul_of_one_le_of_one_le hZ hW
      linarith
    have hbound (y : Phase) (hy' : y ∈ Metric.closedBall (0 : Phase) r) :
        ‖fderiv ℝ (b s) y‖ ≤ (S*5^k) * g z * g w := calc
      _ ≤ S * g y := hDeriv y
      _ ≤ S * (5*(Z*W))^k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos y).le (hy y hy') _) hS
      _ = _ := by dsimp [g,Z,W]; rw [mul_pow, mul_pow]; ring
    have hpair := (convex_closedBall (0 : Phase) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hb.smooth s hs).differentiable (by norm_num) y) hbound hw hz
    refine hpair.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end RieszChaos.ProofsB
