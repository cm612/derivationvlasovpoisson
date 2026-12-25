module

public import ChaosF.Section4.Proofs.FarBSecond
public import ChaosF.Section7.Proofs.OutOGPair
public import ChaosF.Section7.Proofs.PthPropTime

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

theorem out_o_mat_radius {N : ℕ} (hn : 0 < (N : ℝ)) (L : Restart N) (hO : L.Outer) :
    rr L = (N : ℝ) ^ (-0.4989675 : ℝ) := by
  rw [rr, hO.1]
  unfold dPlus sch1 scLam powScale
  conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_add hn, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
  congr 1
  norm_num [eta]

theorem out_o_mat_kernel {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf Λ : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hN : 2 ≤ N) (_hL : L.Ok F Λ) (hO : L.Outer) :
    let B := L.I.Bker F.E b (rr L)
    Measurable (Function.uncurry B) ∧
    (∀ x w, 0 ≤ B x w ∧ B x w ≤ charge N / rr L ^ 3) ∧
    (∀ x w, B x w = B w x) ∧
    ∀ x, (∫⁻ w, ENNReal.ofReal (B x w) ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
      ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N) := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hn₁
  have hr := out_o_mat_radius hn L hO
  have hr₀ : 0 < rr L := hr ▸ (Real.rpow_pos_of_pos hn _)
  have hr₁ : rr L ≤ 1 := by
    rw [hr]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hrN : (N : ℝ)^(-1 : ℝ) ≤ rr L := by
    rw [hr]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hs : L.I.Scales := Or.inr (Or.inl ⟨hO.1,hO.2.1⟩)
  obtain ⟨h₁,h₂,h₃⟩ := far_B_basic L.I F.E hE ht (miss_step_scales L.I hN hs).1 (rr L) hr₀ b
  exact ⟨h₁,h₂,h₃,fun x => (far_B_mean L.I F.E hE ht hN hs _ hr₀ hr₁ hrN b x).2.2⟩

end ChaosF.Proofs
