module

public import RieszChaos.ProofsB.Cut.RowDom
public import RieszChaos.ProofsB.Cut.MomentIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function

def cut_row_moment_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
    ∀ (ι : Type) [Fintype ι] (a : ι ↪ CutTreeBlock N) (tr : Bool), cut_row_card a tr →
    ∀ w : ℝ → ℝ, Measurable w → (∀ t ∈ Icc 0 (signH D.row N), |w t| ≤ 1) →
    let X := fun Z => |∑ i, cut_row_term D n s w (a i) Z|^64
    Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

theorem cut_row_moment (D : CutTrial) (hsign : cut_signed_at D)
    (hm : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → cut_row_moments D n N s)
    (hJ : cut_tree_incident_row_at D) : cut_row_moment_at D := by
  obtain ⟨K,hK,HK⟩ := cut_moment_integral_conditional
  unfold cut_row_moment_at cut_uniform
  filter_upwards [cut_row_pack D hsign,hJ,eventually_gt_atTop (0:ℕ)] with n HP HJ hn
  intro η hη
  obtain ⟨C,hC,HP⟩ := HP η hη
  obtain ⟨E,hE,HJ⟩ := HJ η hη
  refine ⟨2*C + K*E,by positivity,?_⟩
  filter_upwards [HP,HJ,hm,eventually_ge_atTop (1:ℕ)] with N HP HJ hm hN
  intro s hs ι _ a tr ht w hw hwi
  let p := fun i => cut_row_term D n s w (a i)
  let b := fun i => cut_tree_block_marks (a i)
  have hme (i) : Measurable (p i) := cut_row_term_meas D n hN s hw _
  obtain ⟨hi,hb⟩ := HP s hs (hm s hs n hn) ι a tr ht w hw hwi
  obtain ⟨hj,hj'⟩ := HJ s hs ι a (fun i j => (ht.1 i).trans (ht.1 j).symm)
    p hme (fun i Z => cut_row_term_dom D n hN hs hwi (a i) Z)
  obtain ⟨hI,hB⟩ := HK (Config N) ι (productLaw (D.F N) s N) N p b
    (fun i => cut_row_marks (a i)) hme hi hj
  exact ⟨hI,hB.trans ((add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb)
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left hj' hK)).trans_eq (by ring))⟩

end RieszChaos.ProofsB
