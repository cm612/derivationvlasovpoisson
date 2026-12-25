module

public import ChaosF.Section7.Proofs.OutOGApply
public import ChaosF.Section7.Proofs.OutOGMean
public import ChaosF.Section7.Proofs.ArrRepeatSwap
public import ChaosF.Section7.Proofs.ArrRepeatPoint

/-! # Both orientations of the suffix weight -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

theorem out_o_gtest (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) (j : Fin 3) (hj : j ≠ 2) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => ∃ G J, arr_RepGrid L.nn G J ∧
      out_o_GEvent F L b (out_o_GH F L b j G J) Z κ A (charge L.nn / scTau L.nn) S := by
  obtain ⟨B,hB,n,hmean⟩ := out_o_GH_mean P hP Bs T pad Cf cf
  obtain ⟨C,hC,m,n₁,ht⟩ := out_o_gevent P hP Bs T pad Cf cf κ a B hB
    (zero_lt_one.trans_le hκ) ha
  intro Cl ml Ct mt
  refine ⟨C,1,hC,one_pos,m,n+n₁+3,?_⟩
  intro F N L b hn h hok
  obtain ⟨G,J,hg⟩ := arr_rep_grid N (by omega)
  obtain ⟨hmass,hm⟩ := hmean F N L b (by omega) h ⟨_,hok⟩ G J hg j hj
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0 < charge N/scTau N := div_pos (inv_pos.mpr hn') (Real.rpow_pos_of_pos hn' _)
  obtain ⟨V,hV,hv⟩ := ht F N L b (by omega) h ⟨_,hok⟩ _ _ hmass hs hm
  refine ⟨V,hV,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨O,hO,he⟩ := hv Z hZ
  exact ⟨O,hO,fun S hS => ⟨G,J,hg,he S fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2⟩⟩

theorem out_o_gscale {N : ℕ} (hn : 2 ≤ N) :
    (N:ℝ)*scTau N^3*(charge N/scTau N) = scTau N^2 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 0 < scTau N := Real.rpow_pos_of_pos hn' _
  unfold charge
  field_simp

end ChaosF.Proofs
