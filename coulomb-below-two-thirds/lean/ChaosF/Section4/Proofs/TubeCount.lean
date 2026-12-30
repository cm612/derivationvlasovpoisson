module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TubeHit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
/-- Frozen S4.tube_count. The grid selection deletes at most p labels;
the single-tube bound uses the slowed time interval, not a full-length
affine encounter for the fast centres. -/
theorem tube_count_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t∈Set.Icc 0 T, ∀ h r : ℝ, (N:ℝ)^(-1:ℝ) ≤ r → r ≤ h → h ≤ 1 →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z∈G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
        ∀ x v : Pos, ‖x‖ ≤ 2*N^3 → ‖v‖ ≤ 2*N^3 → ∀ u₀∈Set.Icc (-1:ℝ) 1, ∀ l∈Set.Icc 0 (10*h*logScale N^2/(logScale N^2+‖v‖)),
          ((Dᶜ.filter fun j => ‖(Z j).2‖ ≤ logScale N^2 ∧ ∃ u∈Set.Icc u₀ (u₀+l), ‖(x+(u-u₀)•v)-((Z j).1+u•(Z j).2)‖ ≤ 20*r).card:ℝ) ≤ C*logScale N^m*(1+N*h*r^2) := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,0,fun f hf => (hCf hf.C_pos).elim⟩
  let M := 1000000*coarseMassK Cf cf
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (coarseMassK_nonneg Cf cf hCf.le)
  let C := 100+Real.exp (a+2)*M
  have hC : 100 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,2,0,?_⟩
  intro f hf N _ hN t ht h r hr hrh hh
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hn _).trans_le hr
  have hh0 : 0 < h := hr0.trans_le hrh
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hL2 : 1 ≤ logScale N^2 := one_le_pow₀ hL
  let μ := RepulsiveChaos.markLaw f t
  have ht' := dns_stop_padded hf.toDensData ht
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t ht').1
  let q := M*h*logScale N^2*r^2
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨G,hG,hZ⟩ := tube_selection ((fun _ => 0,fun _ => 0),0) μ N hN a ha 98
      (tubeGrid N) (tube_grid_card N hN) (tubeEvent N h r) q hq
      (fun g => tube_event_mass hf ht' N hN h r hr0 hrh g) (fun g _ => tube_event_meas N h r g)
  refine ⟨G,?_ ,?_⟩
  · exact hG
  intro Z hZG
  obtain ⟨D,hD,hcount⟩ := hZ Z hZG
  refine ⟨D, hD.trans ?_,?_⟩
  · have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
    have hCL : 1 ≤ C*logScale N^2 := by nlinarith
    calc
      _ = 1*likelihoodScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCL hp
  intro x v hx hv u₀ hu₀ l hl
  obtain ⟨g,hg,hcover⟩ := tube_grid_covers N hN h r hr hrh hh x v hx hv u₀ hu₀ l hl
  have hsub : Dᶜ.filter (fun j => ‖(Z j).2‖ ≤ logScale N^2 ∧ ∃ u∈Set.Icc u₀ (u₀+l),
      ‖(x+(u-u₀)•v)-((Z j).1+u•(Z j).2)‖ ≤ 20*r) ⊆
      univ.filter (fun j => j∉D ∧ Z j∈tubeEvent N h r g) := by
    intro j hj
    have hhj := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,mem_compl.mp hhj.1,hcover hhj.2⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((hcount g hg).trans ?_)
  have hL' : 98*logScale N+2 ≤ 100*logScale N^2 := by nlinarith
  change (98:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q+2 ≤ C*logScale N^2*(1+(N:ℝ)*h*r^2)
  have hC' : Real.exp (a+2)*M ≤ C := by unfold C; linarith
  calc
    _ = (98*logScale N+2)+Real.exp (a+2)*M*logScale N^2*((N:ℝ)*h*r^2) := by unfold q; ring
    _ ≤ C*logScale N^2+C*logScale N^2*((N:ℝ)*h*r^2) :=
      add_le_add (hL'.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    _ = _ := by ring
end ChaosF.Proofs
