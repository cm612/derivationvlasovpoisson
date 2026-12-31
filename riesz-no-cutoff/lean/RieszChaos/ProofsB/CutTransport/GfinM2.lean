module

public import RieszChaos.ProofsB.CutTransport.GfinM1
public import RieszChaos.ProofsB.M7Score.CutDetBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Scalar multiplication commutes with the derivative of a real function. -/
lemma gfm_fderiv_const_mul_apply (k : ℝ) (L : Phase × Phase → ℝ) (x v : Phase × Phase) :
    fderiv ℝ (fun p => k * L p) x v = k * fderiv ℝ L x v := by
  by_cases hk : k = 0
  · subst hk
    simp
  by_cases hL : DifferentiableAt ℝ L x
  · rw [fderiv_const_mul hL]
    simp
  · have hL' : ¬ DifferentiableAt ℝ (fun p => k * L p) x := by
      intro h
      apply hL
      have h2 := h.const_mul k⁻¹
      have hfun : (fun p => k⁻¹ * (k * L p)) = L := by
        funext p
        field_simp
      rw [hfun] at h2
      exact h2
    rw [fderiv_zero_of_not_differentiableAt hL', fderiv_zero_of_not_differentiableAt hL]
    simp

/-- Item M2: `cut_LT` is linear in the symbol. -/
theorem gfm_cut_LT_smul {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (a : ℝ → Phase → Pos) (k : ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (s : ℝ) {N : ℕ}
    (i j : Fin N) (u : ℝ) (Z : Config N) :
    RieszChaos.ProofsB.cut_LT flow (fun t z => k • a t z) χ row n s i j u Z =
      k * RieszChaos.ProofsB.cut_LT flow a χ row n s i j u Z := by
  unfold RieszChaos.ProofsB.cut_LT
  dsimp only
  have key : (fun p : Phase × Phase =>
      ⟪k • a (s + u) p.1 - k • a (s + u) p.2,
        predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
        (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))) =
      fun p : Phase × Phase => k *
        (⟪a (s + u) p.1 - a (s + u) p.2,
          predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
          (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))) := by
    funext p
    rw [← smul_sub, real_inner_smul_left]
    ring
  rw [key, gfm_fderiv_const_mul_apply]

/-- Item M2 for the good part: the scalar rescaling of the symbol at each `N`. -/
theorem gfm_m7sc_smul (lawN : ℕ → ℝ → Phase → ℝ) (a : ℕ → ℝ → Phase → Pos) (c : ℕ → ℝ)
    (hc : ∀ N, 0 ≤ c N) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ) :
    m7sc_scoreGoodPartRow_gen lawN (fun M t z => c M • a M t z) α T f χ row flow n s N =
      c N * m7sc_scoreGoodPartRow_gen lawN a α T f χ row flow n s N := by
  unfold m7sc_scoreGoodPartRow_gen
  beta_reduce
  have hpt : ∀ (u : ℝ) (i j : Fin N) (Z : Config N),
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (fun t z => c N • a N t z) χ row n s i j u Z|) =
      c N * (goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (a N) χ row n s i j u Z|)) := by
    intro u i j Z
    rw [gfm_cut_LT_smul, abs_mul, abs_of_nonneg (hc N)]
    ring
  simp only [hpt, MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

end RieszChaos.ProofsB.S11
