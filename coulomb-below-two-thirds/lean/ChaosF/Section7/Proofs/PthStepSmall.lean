module

public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # The physical separation stays inside each reference ball -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

theorem pth_step_small {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N}
    {K c Λ : ℝ} {S : Finset (Fin N)} {i j k : Fin N} (hN : 2 ≤ N)
    (hok : L.Ok F Λ) (hc : c ≤ 1/8) (hr : RegPair F L Z K c S i j)
    (hk : k ∈ (S.erase i).erase j) (back : Bool) (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b) :
    L.I.h * (dvv F L Z i + dvv F L Z k) ≤
      (scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1‖)/4 := by
  have hd (l : Fin N) : 0 ≤ dvv F L Z l := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨p,_,rfl⟩
    exact norm_nonneg _
  have hlen := pth_regular_flow_scales hN L hok.level
  have hh := hlen.2.1.trans hlen.2.2.1
  have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hak := Finset.mem_erase.mp hk
  have hik := Finset.mem_erase.mp hak.2
  have ht' : t ∈ Icc F.α F.θ :=
    ⟨hok.start.trans ht.1,ht.2.trans (hok.suffix.trans hok.stop)⟩
  have hk' := hr.third i (by simp) k hik.2 hik.1 hak.1 back t ht'
  refine (mul_le_mul_of_nonneg_right hh (add_nonneg (hd i) (hd k))).trans ?_
  rw [mul_add]
  refine (add_le_add (hr.small.1.trans (mul_le_mul_of_nonneg_right hc hR))
    (hk'.trans (mul_le_mul_of_nonneg_right hc (add_nonneg hR (norm_nonneg _))))).trans ?_
  linarith [norm_nonneg (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1]

end ChaosF.Proofs
