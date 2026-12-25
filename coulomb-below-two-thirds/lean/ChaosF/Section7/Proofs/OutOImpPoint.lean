module

public import ChaosF.Section7.Proofs.OutOImpPointWeighted
public import ChaosF.Section7.Proofs.OutODrowPoint

/-! # Exterior impulse excess at both receivers of a tuple -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

theorem out_o_imp_point {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    {pad Cf cf C : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hn : 3 ≤ N)
    (hh : 0 < L.I.h) (hq : charge N ≤ rr L) (hC : 0 ≤ C)
    (hscale : C*L.I.h*rr L ≤ T0 L/2)
    (hbias : ∀ (x : Phase) (w : ℝ → ℝ) (u : ℝ), u ∈ Icc L.I.a L.I.b → |w u| ≤ 1 →
      ‖((N:ℝ)-3) • (∫ z, out_o_tail_g F.E L.I b χ (rr L) w x u z
          ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) -
        w u • ChaosF.E F.E.f u (F.E.φ u (L.I.from' b) x).1‖ ≤ C*rr L)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K)
    (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    scLam N * (max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) +
      max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L) - 100*out_o_Grep F L b Z i j k) ≤
      out_o_impulse_row F L b χ J Z (Z i) + out_o_impulse_row F L b χ J Z (Z k) +
        (out_o_impulse_row F L b χ K Z (Z i) + out_o_impulse_row F L b χ K Z (Z k)) := by
  let w (u : ℝ) := (L.I.b-u)/L.I.h
  let G := out_o_G F L b
  let row := out_o_impulse_row F L b χ
  let imp (p : Fin N) := jimp F L χ (L.I.from' b) Z p
  have hw : Continuous w := (continuous_const.sub continuous_id).div_const _
  have hw₁ (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) : |w u| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu.2) hh.le)]
    exact (div_le_one hh).mpr ((sub_le_sub_left hu.1 _).trans ht.length)
  have h₁ (u : ℝ) (_hu : u ∈ Icc L.I.a L.I.b) : |(1:ℝ)| ≤ 1 := by simp
  have hlam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hex₀ (v : ℝ → ℝ) (S : Finset (Fin N)) (x : Phase) :
      0 ≤ out_o_excess F L b χ v S Z x :=
    mul_nonneg hlam (le_max_left _ _)
  have hrec (p q t : Fin N) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
      (hu' : J ∪ K = ((Finset.univ.erase p).erase q).erase t) :
      scLam N * max 0 (‖imp p‖ - T0 L) ≤
        row J Z (Z p) + row K Z (Z p) + scLam N*(100*(G (Z p) (Z q) + G (Z p) (Z t))) := by
    have hpos := out_o_imp_point_weighted F L b Z hE ht χ hχ hn hq hC hscale w hw hw₁
      p q t hpq hpt hqt (fun u hu => hbias (Z p) w u hu (hw₁ u hu)) J K hd hu'
    have hvel := out_o_imp_point_weighted F L b Z hE ht χ hχ hn hq hC hscale
      (fun _ => 1) continuous_const h₁ p q t hpq hpt hqt
      (fun u hu => hbias (Z p) (fun _ => 1) u hu (h₁ u hu)) J K hd hu'
    change scLam N * max 0 (‖(imp p).1‖ - T0 L) ≤ _ at hpos
    simp only [one_smul] at hvel
    change scLam N * max 0 (‖(imp p).2‖ - T0 L) ≤ _ at hvel
    rw [Prod.norm_def]
    rcases le_total ‖(imp p).1‖ ‖(imp p).2‖ with hp | hp
    · rw [max_eq_right hp]
      change _ ≤ out_o_impulse_row F L b χ J Z (Z p) + out_o_impulse_row F L b χ K Z (Z p) + _
      unfold out_o_impulse_row
      linarith only [hvel, hex₀ w J (Z p), hex₀ w K (Z p)]
    · rw [max_eq_left hp]
      change _ ≤ out_o_impulse_row F L b χ J Z (Z p) + out_o_impulse_row F L b χ K Z (Z p) + _
      unfold out_o_impulse_row
      linarith only [hpos, hex₀ (fun _ => 1) J (Z p), hex₀ (fun _ => 1) K (Z p)]
  have hsym (x z : Phase) : G x z = G z x := by
    unfold G out_o_G
    simp only [Prod.fst_sub, norm_sub_rev (F.E.φ _ _ x).1 (F.E.φ _ _ z).1]
  have hswap : J ∪ K = ((Finset.univ.erase k).erase i).erase j := by
    rw [hu, Finset.erase_right_comm (s := Finset.univ.erase i) (a := j) (b := k),
      Finset.erase_right_comm (s := Finset.univ) (a := i) (b := k)]
  have hi := hrec i j k hij hik hjk hu
  have hk := hrec k i j hik.symm hjk.symm hij hswap
  rw [hsym (Z k) (Z i), hsym (Z k) (Z j)] at hk
  have hr : 0 < rr L := (inv_pos.mpr (Nat.cast_pos.mpr (show 0 < N by omega))).trans_le hq
  have hg : 0 ≤ G (Z j) (Z k) := ((out_o_G_bounds F L b hE ht hr).2 _ _).1
  have hpay : 0 ≤ scLam N * (100 * G (Z j) (Z k)) := by positivity
  change scLam N * (max 0 (‖imp i‖ - T0 L) + max 0 (‖imp k‖ - T0 L) -
    100*(G (Z i) (Z j) + 2*(G (Z i) (Z k) + G (Z j) (Z k)))) ≤
    row J Z (Z i) + row J Z (Z k) + (row K Z (Z i) + row K Z (Z k))
  linarith only [hi, hk, hpay]

end ChaosF.Proofs
