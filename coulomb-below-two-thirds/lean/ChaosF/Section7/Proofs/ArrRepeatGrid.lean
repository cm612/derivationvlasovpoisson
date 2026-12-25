module

public import ChaosF.Section7.Proofs.ArrPositiveSum
public import ChaosF.Section7.Proofs.ArrRepeatDefs

/-! # The two families of dyadic radii for one repeated source -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

structure arr_RepGrid (N : ℕ) (G J : Finset ℝ) : Prop where
  past : ∀ r ∈ G, 0 < r
  matrix : ∀ v ∈ J, scRf N ≤ v
  cover : ∀ x ∈ Icc ((N:ℝ)^10)⁻¹ ((N:ℝ)^6), ∃ r ∈ G, x ≤ r ∧ r ≤ 2*x
  cover' : ∀ x ∈ Icc (scRf N) ((N:ℝ)^6), ∃ v ∈ J, x ≤ v ∧ v ≤ 2*x
  card : (G.card : ℝ) ≤ 64*logScale N
  card' : (J.card : ℝ) ≤ 64*logScale N

theorem arr_rep_grid (N : ℕ) (hn : 3 ≤ N) : ∃ G J, arr_RepGrid N G J := by
  obtain ⟨R,hR,_,hr,hcov⟩ := arr_positive_grid hn
  let G := R.image fun r => 2*r
  let J := G.filter fun r => scRf N ≤ r
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : Real.log N ≤ logScale N :=
    Real.log_le_log (by linarith) (by linarith : (N:ℝ) ≤ 2*N)
  have hG : (G.card:ℝ) ≤ 64*logScale N :=
    (Nat.cast_le.mpr (Finset.card_image_le (s:=R) (f:=fun r => 2*r))).trans
      (hR.trans (by gcongr))
  have hcov' (x) (hx : x ∈ Icc ((N:ℝ)^10)⁻¹ ((N:ℝ)^6)) :
      ∃ r ∈ G, x ≤ r ∧ r ≤ 2*x := by
    obtain ⟨r,hmem,h₁,h₂⟩ := hcov x hx
    exact ⟨2*r,Finset.mem_image_of_mem _ hmem,h₂,by linarith⟩
  refine ⟨G,J,?_,fun _ hv => (Finset.mem_filter.mp hv).2,hcov',?_,hG,
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hG⟩
  · intro r he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact mul_pos (by norm_num) (hr _ hv)
  intro x hx
  have hR' : ((N:ℝ)^10)⁻¹ ≤ scRf N := by
    rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  obtain ⟨r,hr,h₁,h₂⟩ := hcov' x ⟨hR'.trans hx.1,hx.2⟩
  exact ⟨r,Finset.mem_filter.mpr ⟨hr,hx.1.trans h₁⟩,h₁,h₂⟩

end ChaosF.Proofs
