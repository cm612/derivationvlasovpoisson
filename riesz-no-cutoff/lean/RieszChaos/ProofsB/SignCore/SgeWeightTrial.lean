module

public import RieszChaos.ProofsB.SignCore.SgeContract
public import RieszChaos.ProofsB.SignCore.SgeHullCost
public import RieszChaos.ProofsB.SignCore.SgeRestrict

/-! # Admissible weights on the trial neighbourhood -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter Metric
open scoped Topology

theorem sge_trial_block (D : CutTrial) (r m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N₀ : ℕ in atTop, ∀ p : SgmPar D r N₀, ∀ x : SgmX r,
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ)^(-κ)) →
        ∀ F, sgwBlock (sgmW₀ κ p x) m F ≤ 1 := by
  obtain ⟨C,_,hc⟩ := sgw_small m
  have hl : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hl.eventually_lt_const zero_lt_one)
  filter_upwards [eventually_ge_atTop n] with N₀ hN₀ p x he F
  have hn1 : (1:ℝ) ≤ p.N := by exact_mod_cast p.hN.2
  have hu : (p.N : ℝ) ^ (-κ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  unfold sgwBlock
  by_cases hs : F.card ≤ 1
  · exact (sgwAn_small (by simpa using hs)).le
  · exact (hc he hu _ (by simpa using (show 2 ≤ F.card by omega))).trans
      (hn p.N (hN₀.trans p.hN.1)).le

theorem sge_trial_weight (D : CutTrial) (r m : ℕ) {κ : ℝ} (hκ : 0 < κ) (δ δ₀ : ℝ) :
    ∀ᶠ N₀ : ℕ in atTop, (∀ p : SgmPar D r N₀, ∀ x ∈ sgmU δ δ₀ p,
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ)^(-κ))) →
      SgqWeight (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) := by
  filter_upwards [sge_trial_block D r m hκ] with N₀ hu he
  exact sgq_hull (w₀ := fun p F x => sgwBlock (sgmW₀ κ p x) m F)
    (fun _ => isOpen_thickening)
    (fun p _ x => sgwAn_nonneg (sge_contract_nonneg κ p x) m _)
    (fun p x hx => hu p x (he p x hx))

#print axioms sge_trial_block
#print axioms sge_trial_weight
end RieszChaos.ProofsB
