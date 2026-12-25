module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section

namespace ChaosF.Proofs
open Set
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

private theorem pth_suffix_length_pos {N : ℕ} (F : Pred) (L : Restart N) {Λ : ℝ}
    (hN : 2 ≤ N) (hok : L.Ok F Λ) : 0 < L.ℓ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases hok.level with h | h
  · rw [h.2.2.1]
    exact Real.rpow_pos_of_pos hn _
  · rw [h.2.2.1]
    exact Real.rpow_pos_of_pos hn _

/-- The individual suffix displacement is at most its normalized supremum times the suffix length. -/
theorem pth_suffix_error_point {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T'))
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
    ‖(F.path L.I.b (Z L.I.b) i t).1 - ((F.path L.I.a (Z L.I.a) i t).1 + U i t)‖ ≤
      L.ℓ * err F L Z U i := by
  have ha : F.Setup L.I.a P Bs T pad Cf cf N := hsetup false
  have hb : F.Setup L.I.b P Bs T pad Cf cf N := hsetup true
  have hab : 0 ≤ L.I.b := ha.ok.start.trans (hok.start.trans hok.order)
  have he : L.T' ≤ F.E.T := hok.stop.trans ha.ok.stop
  have hta : L.I.a ∈ Icc 0 F.E.T := ⟨ha.ok.start.trans ha.mem.1, ha.mem.2.trans ha.ok.stop⟩
  have htb : L.I.b ∈ Icc 0 F.E.T := ⟨hab, hb.mem.2.trans hb.ok.stop⟩
  have hca := (pi_path_cont L.I.a (Z L.I.a) pad Cf cf ha.env hta hab he i).fst
  have hcb := (pi_path_cont L.I.b (Z L.I.b) pad Cf cf hb.env htb hab he i).fst
  have hc := (hcb.sub (hca.add (hU i))).norm
  have hbd := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hℓ := pth_suffix_length_pos F L hN hok
  rw [err, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
  exact le_csSup hbd ⟨t, ht, rfl⟩

/-- The normalized suffix error is nonnegative on each label. -/
theorem pth_suffix_error_nonneg {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T')) (i : Fin N) :
    0 ≤ err F L Z U i := by
  have hℓ := pth_suffix_length_pos F L hN hok
  have h := pth_suffix_error_point F L Z U P Bs T pad Cf cf Λ hN hsetup hok hU i L.I.b ⟨le_rfl, hok.suffix⟩
  exact (mul_nonneg_iff_of_pos_left hℓ).mp ((norm_nonneg _).trans h)

/-- A relative displacement on the suffix costs the sum of the two individual errors. -/
theorem pth_suffix_error {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T')) :
    ∀ i k, ∀ t ∈ Icc L.I.b L.T',
      ‖((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
        (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤ L.ℓ * (err F L Z U i + err F L Z U k) := by
  intro i k t ht
  let d (j : Fin N) := (F.path L.I.b (Z L.I.b) j t).1 - ((F.path L.I.a (Z L.I.a) j t).1 + U j t)
  have he : ((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
      (F.rel L.I.b (Z L.I.b) i k t).1 = d k - d i := by
    simp only [Pred.rel, Prod.fst_sub, d]
    abel
  rw [he, mul_add, add_comm (L.ℓ * err F L Z U i)]
  exact (norm_sub_le _ _).trans (add_le_add
    (pth_suffix_error_point F L Z U P Bs T pad Cf cf Λ hN hsetup hok hU k t ht)
    (pth_suffix_error_point F L Z U P Bs T pad Cf cf Λ hN hsetup hok hU i t ht))

end ChaosF.Proofs
