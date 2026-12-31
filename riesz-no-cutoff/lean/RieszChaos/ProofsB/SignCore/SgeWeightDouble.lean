module

public import RieszChaos.ProofsB.SignCore.SgeWeightBlocks

/-! # Both orders of each link in the contracted graph -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

theorem sge_edge_double {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ θ : ℝ} (h : SgwEdge ω ρ) (hd : ∀ a, ω s(a,a) = 0)
    (hρ : 2 * ρ ≤ θ) (hθ : θ ≤ 1) :
    SgwEdge (fun e => 2 * ω e) θ := by
  apply sge_edge_of_row (fun e => mul_nonneg (by norm_num) (h.nonneg e))
    (fun a => by simp [hd]) hθ
  intro a
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.row a) (by norm_num : (0:ℝ) ≤ 2)).trans hρ

theorem sge_block_edge_double {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ : 0 < κ) (hsmall : κ ≤ predictionKappa / 4) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, ∀ Z : Config N,
      SgeRowsGood 1 α T f χ row flow s N Z →
      ∀ {r : ℕ} {blocks : Fin r → SignBlock N}, SignBlocksDisjoint blocks →
        SgwEdge (fun e => 2 * sgeBlockWeight κ row N flow.Φ s Z blocks e)
          ((N : ℝ) ^ (-κ)) := by
  let c := (predictionKappa - κ) / 2 - κ
  have hc : 0 < c := by dsimp [c]; linarith
  have hl : Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sge_block_edge (flow := flow) (χ := χ) hrow
    (show κ < predictionKappa by linarith) (show (0:ℝ) ≤ 1 by norm_num),
    hl.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 2),
    eventually_ge_atTop 1] with N hb ht hN s Z hg r blocks hd
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply sge_edge_double (hb s Z hg hd) (fun a => by simp [sgeBlockWeight]) _
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  rw [show -(predictionKappa - κ) / 2 = -c + -κ by dsimp [c]; ring,
    Real.rpow_add (by linarith : (0:ℝ) < N), ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)

#print axioms sge_edge_double
#print axioms sge_block_edge_double

end RieszChaos.ProofsB
