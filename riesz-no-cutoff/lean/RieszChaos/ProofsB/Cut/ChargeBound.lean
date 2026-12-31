module

public import RieszChaos.ProofsB.Cut.ChargeIntegral
public import RieszChaos.ProofsB.Cut.ChargeIncident
public import RieszChaos.ProofsB.Cut.ChargeDom
public import RieszChaos.ProofsB.Cut.RowAssembly

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

def cut_charge_bound_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
    ∃ Y : Config N → ℝ, Integrable Y (productLaw (D.F N) s N) ∧
      (∫ Z, Y Z ∂productLaw (D.F N) s N) ≤ B ∧ ∀ Z, |cut_row_rest D n N s Z|^64 ≤ Y Z

set_option maxHeartbeats 550000 in
theorem cut_charge_bound (D : CutTrial) (hd : cut_charge_disjoint_at D)
    (hj : cut_tree_incident_row_at D) : cut_charge_bound_at D := by
  obtain ⟨K,hK,HK⟩ := cut_charge_moment
  unfold cut_charge_bound_at cut_uniform
  filter_upwards [cut_charge_integral D hd,hj] with n HP HJ
  intro η hη
  obtain ⟨C,hC,HP⟩ := HP η hη
  obtain ⟨E,hE,HJ⟩ := HJ η hη
  refine ⟨2^64*(2*C + K*(4^32*E)),by positivity,?_⟩
  filter_upwards [HP,HJ,eventually_ge_atTop (1:ℕ)] with N HP HJ hN
  intro s hs
  let μ := productLaw (D.F N) s N
  let q := fun a => cut_tree_block_impulse D n N s (cut_charge_visit N a)
  have hq (a) (Z) : |q a Z| ≤ q a Z := by
    have hn := cut_row_term_dom D n hN hs (w := fun _ => 0) (by simp)
      (cut_charge_visit N a) Z
    exact (abs_of_nonneg ((abs_nonneg _).trans hn)).le
  obtain ⟨hi,hb⟩ := HP s hs
  obtain ⟨hj,hj'⟩ := HJ s hs _ (cut_charge_visit N)
    (fun a b => (cut_charge_visit_triple a).trans (cut_charge_visit_triple b).symm)
    q (fun _ => cut_tree_block_impulse_meas D n N s hN _) hq
  let P := fun Z => cut_pack (fun a : CutChargeIndex N => cut_charge_piece D n s a Z)
    cut_charge_marks 64 Finset.univ
  let J := fun Z => cut_J (fun e => q e Z)
    (fun e => cut_tree_block_marks (cut_charge_visit N e)) Finset.univ ^ 32
  let Y := fun Z => (2:ℝ)^64 * (2 * P Z + K * (4^32 * J Z))
  have hy : Integrable Y μ :=
    ((hi.const_mul 2).add ((hj.const_mul (4^32)).const_mul K)).const_mul (2^64)
  refine ⟨Y,hy,?_,?_⟩
  · unfold Y
    rw [integral_const_mul, integral_add (hi.const_mul 2) ((hj.const_mul (4^32)).const_mul K),
      integral_const_mul,integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num :
      (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj'
      (by positivity : (0:ℝ) ≤ 4^32)) hK)) (by positivity : (0:ℝ) ≤ 2^64)).trans_eq (by ring)
  · intro Z
    have hn := fun a : CutChargeIndex N => cut_charge_nonneg D n s a Z
    have hh := HK _ N _ cut_charge_marks
      (fun a => ⟨a.1.1,by simp [cut_charge_marks]⟩) hn
    rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => hn a)] at hh
    refine (pow_le_pow_left₀ (abs_nonneg _) (cut_charge_remainder D n N hN hs Z) 64).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cut_charge_J D n N hN hs Z) hK))) (by positivity)

end RieszChaos.ProofsB
