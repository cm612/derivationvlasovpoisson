module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailJoin
public import ChaosF.Section7.Proofs.OutOGPair
public import ChaosF.Section4.Proofs.PointwiseContinuity

/-! # Removing repeated labels from a time-weighted exterior impulse -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7

private theorem out_o_imp_sum_split {N : ℕ} (f : Fin N → Pos) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K)
    (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    ∑ l ∈ Finset.univ.erase i, f l = (∑ l ∈ J, f l) + (∑ l ∈ K, f l) + f j + f k := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hk : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.sum_union hd, hu, add_right_comm,
    Finset.sum_erase_add (s := (Finset.univ.erase i).erase j) f hk,
    Finset.sum_erase_add (s := Finset.univ.erase i) f hj]

private theorem out_o_imp_card {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K)
    (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    (J.card : ℝ) + (K.card : ℝ) = (N : ℝ)-3 := by
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hk : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
  have hcard := Finset.card_union_of_disjoint hd
  have h₁ := Finset.card_erase_add_one hi
  have h₂ := Finset.card_erase_add_one hj
  have h₃ := Finset.card_erase_add_one hk
  rw [hu] at hcard
  rw [Finset.card_univ, Fintype.card_fin] at h₁
  have hNat : J.card + K.card + 3 = N := by omega
  have hReal : (J.card : ℝ) + (K.card : ℝ) + 3 = (N : ℝ) := by exact_mod_cast hNat
  linarith

set_option maxHeartbeats 700000 in
theorem out_o_imp_point_weighted {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    {pad Cf cf C : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hn : 3 ≤ N)
    (hq : charge N ≤ rr L) (hC : 0 ≤ C) (hscale : C*L.I.h*rr L ≤ T0 L/2)
    (w : ℝ → ℝ) (hw : Continuous w) (hw₁ : ∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hbias : ∀ u ∈ Icc L.I.a L.I.b,
      ‖((N:ℝ)-3) • (∫ z, out_o_tail_g F.E L.I b χ (rr L) w (Z i) u z
          ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) -
        w u • ChaosF.E F.E.f u (F.E.φ u (L.I.from' b) (Z i)).1‖ ≤ C*rr L)
    (J K : Finset (Fin N)) (hd : Disjoint J K)
    (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    scLam N * max 0 (‖∫ u in L.I.a..L.I.b, w u •
      (charge N • ∑ l ∈ Finset.univ.erase i,
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' b) Z i l u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' b) Z i u).1)‖ - T0 L) ≤
      out_o_excess F L b χ w J Z (Z i) + out_o_excess F L b χ w K Z (Z i) +
        scLam N * (100*(out_o_G F L b (Z i) (Z j) + out_o_G F L b (Z i) (Z k))) := by
  let I := L.I
  let s := I.from' b
  let r := rr L
  let μ := RepulsiveChaos.markLaw F.E.f s
  let g := out_o_tail_g F.E I b χ r w (Z i)
  let m (u : ℝ) := ∫ z, g u z ∂μ
  let field (u : ℝ) := w u • ChaosF.E F.E.f u (F.E.φ u s (Z i)).1
  let A (S : Finset (Fin N)) (u : ℝ) := ∑ l ∈ S, (g u (Z l) - m u)
  let e (u : ℝ) := ((N : ℝ)-3) • m u - field u
  let D (u : ℝ) := w u • (charge N • ∑ l ∈ Finset.univ.erase i,
    outForce χ F.E.ζ (F.E.ε N) r (F.rel s Z i l u).1 - ChaosF.E F.E.f u (F.path s Z i u).1)
  have hn₀ : 0 < N := by omega
  have hr : 0 < r := (inv_pos.mpr (Nat.cast_pos.mpr hn₀)).trans_le hq
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _
  have hq₀ : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hp := miss_padded hE ht
  have hs := hp (miss_from_mem ht b)
  let : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s hs).1
  have hφ (x : Phase) : ContinuousOn (fun u => F.E.φ u s x) (Icc I.a I.b) := fun u hu =>
    (hE.flow.deriv s hs u (hp hu) x).continuousAt.continuousWithinAt
  have hK : Continuous (outForce χ F.E.ζ (F.E.ε N) r) := by
    have hc := pointwise_core_cont hE.cut hε
    unfold outForce radialForce
    exact hc.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hc)
  have hgc (z : Phase) : ContinuousOn (fun u => g u z) (Icc I.a I.b) := by
    exact hw.continuousOn.smul ((hK.comp_continuousOn ((hφ (Z i)).fst.sub (hφ z).fst)).const_smul (charge N))
  have hgm (u : ℝ) (hu : u ∈ Icc I.a I.b) : Measurable (g u) := by
    have hc : Continuous (F.E.φ u s) := by
      apply hE.flow.joint_continuous.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact fun z => ⟨hp hu, hs, mem_univ z⟩
    exact ((hK.comp ((continuous_const (y := (F.E.φ u s (Z i)).1)).sub hc.fst)).const_smul
      (charge N) |>.const_smul (w u)).measurable
  have hgb (u : ℝ) (hu : u ∈ Icc I.a I.b) (z : Phase) : ‖g u z‖ ≤ charge N*(16/r^2) := by
    unfold g out_o_tail_g
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hq₀]
    exact (mul_le_of_le_one_left (mul_nonneg hq₀ (norm_nonneg _)) (hw₁ u hu)).trans
      (mul_le_mul_of_nonneg_left (xt_out_le hχ hE.cut hε hr _).2 hq₀)
  have hmc : ContinuousOn m (Icc I.a I.b) := continuousOn_of_dominated
    (fun u hu => (hgm u hu).aestronglyMeasurable)
    (fun u hu => ae_of_all μ (hgb u hu)) (integrable_const _) (ae_of_all μ hgc)
  have hfc : ContinuousOn field (Icc I.a I.b) := by
    have hc := pointwise_field_cont hE I ht b (fun _ => Z) i
    exact hw.continuousOn.smul hc
  have hAc (S : Finset (Fin N)) : ContinuousOn (A S) (Icc I.a I.b) :=
    continuousOn_finsetSum _ (fun l _ => (hgc (Z l)).sub hmc)
  have hec : ContinuousOn e (Icc I.a I.b) := (hmc.const_smul ((N : ℝ)-3)).sub hfc
  have hAsum (S : Finset (Fin N)) (u : ℝ) :
      A S u = (∑ l ∈ S, g u (Z l)) - (S.card : ℝ) • m u := by
    simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hD (u : ℝ) : D u = A J u + A K u + g u (Z j) + g u (Z k) + e u := by
    unfold D
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
    change (∑ l ∈ Finset.univ.erase i, g u (Z l)) - field u = _
    rw [out_o_imp_sum_split (fun l => g u (Z l)) hij hik hjk J K hd hu, hAsum, hAsum]
    unfold e
    rw [← out_o_imp_card hij hik hjk J K hd hu, add_smul]
    abel
  have hInt : (∫ u in I.a..I.b, D u) =
      (∫ u in I.a..I.b, A J u) + (∫ u in I.a..I.b, A K u) +
      (∫ u in I.a..I.b, g u (Z j)) + (∫ u in I.a..I.b, g u (Z k)) +
      (∫ u in I.a..I.b, e u) := by
    simp_rw [hD]
    have hJ := (hAc J).intervalIntegrable_of_Icc (μ := volume) ht.order
    have hK' := (hAc K).intervalIntegrable_of_Icc (μ := volume) ht.order
    have hj := (hgc (Z j)).intervalIntegrable_of_Icc (μ := volume) ht.order
    have hk := (hgc (Z k)).intervalIntegrable_of_Icc (μ := volume) ht.order
    have he := hec.intervalIntegrable_of_Icc (μ := volume) ht.order
    rw [intervalIntegral.integral_add (((hJ.add hK').add hj).add hk) he,
      intervalIntegral.integral_add ((hJ.add hK').add hj) hk,
      intervalIntegral.integral_add (hJ.add hK') hj, intervalIntegral.integral_add hJ hK']
  have heB : ‖∫ u in I.a..I.b, e u‖ ≤ T0 L/2 := calc
    _ ≤ ∫ u in I.a..I.b, ‖e u‖ := intervalIntegral.norm_integral_le_integral_norm ht.order
    _ ≤ ∫ _u in I.a..I.b, C*r := intervalIntegral.integral_mono_on ht.order
      (hec.norm.intervalIntegrable_of_Icc (μ := volume) ht.order) intervalIntegrable_const hbias
    _ = (I.b-I.a)*(C*r) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht.length (mul_nonneg hC hr.le)).trans
      (by dsimp [r, I]; linarith only [hscale])
  have hgB (z : Phase) : ‖∫ u in I.a..I.b, g u z‖ ≤ 100*out_o_G F L b (Z i) z := by
    let p (u : ℝ) := ((r + ‖(F.E.φ u s (Z i) - F.E.φ u s z).1‖)^2)⁻¹
    have hpc : ContinuousOn p (Icc I.a I.b) :=
      ((continuousOn_const.add (((hφ (Z i)).sub (hφ z)).fst.norm)).pow 2).inv₀
        (fun u _ => (pow_pos (add_pos_of_pos_of_nonneg hr (norm_nonneg _)) 2).ne')
    calc
      _ ≤ ∫ u in I.a..I.b, ‖g u z‖ := intervalIntegral.norm_integral_le_integral_norm ht.order
      _ ≤ ∫ u in I.a..I.b, 100*charge N*p u :=
        intervalIntegral.integral_mono_on ht.order ((hgc z).norm.intervalIntegrable_of_Icc (μ := volume) ht.order)
          ((continuousOn_const.mul hpc).intervalIntegrable_of_Icc (μ := volume) ht.order)
          (fun u hu => out_o_tail_rr_bound hn₀ F L hE χ hχ hr b w (Z i) z u (hw₁ u hu))
      _ = _ := by unfold out_o_G; rw [intervalIntegral.integral_const_mul, mul_assoc]
  have hrow (S : Finset (Fin N)) :
      (∫ u in I.a..I.b, A S u) = out_o_tail_Z F.E L.I b χ (rr L) w S Z (Z i) := rfl
  have hbound : ‖∫ u in I.a..I.b, D u‖ ≤
      ‖out_o_tail_Z F.E L.I b χ (rr L) w J Z (Z i)‖ +
      ‖out_o_tail_Z F.E L.I b χ (rr L) w K Z (Z i)‖ + T0 L/2 +
      100*(out_o_G F L b (Z i) (Z j) + out_o_G F L b (Z i) (Z k)) := by
    rw [hInt, hrow J, hrow K]
    have h₁ := norm_add_le (∫ u in I.a..I.b, A J u) (∫ u in I.a..I.b, A K u)
    have h₂ := norm_add_le ((∫ u in I.a..I.b, A J u) + (∫ u in I.a..I.b, A K u)) (∫ u in I.a..I.b, g u (Z j))
    have h₃ := norm_add_le (((∫ u in I.a..I.b, A J u) + (∫ u in I.a..I.b, A K u)) + (∫ u in I.a..I.b, g u (Z j))) (∫ u in I.a..I.b, g u (Z k))
    have h₄ := norm_add_le ((((∫ u in I.a..I.b, A J u) + (∫ u in I.a..I.b, A K u)) + (∫ u in I.a..I.b, g u (Z j))) + (∫ u in I.a..I.b, g u (Z k))) (∫ u in I.a..I.b, e u)
    rw [hrow J, hrow K] at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄,hgB (Z j),hgB (Z k),heB]
  let X := ‖out_o_tail_Z F.E L.I b χ (rr L) w J Z (Z i)‖ - T0 L/4
  let Y := ‖out_o_tail_Z F.E L.I b χ (rr L) w K Z (Z i)‖ - T0 L/4
  let G := 100*(out_o_G F L b (Z i) (Z j) + out_o_G F L b (Z i) (Z k))
  have hG : 0 ≤ G := mul_nonneg (by norm_num)
    (add_nonneg ((out_o_G_bounds F L b hE ht hr).2 _ _).1
      ((out_o_G_bounds F L b hE ht hr).2 _ _).1)
  change scLam N * max 0 (‖∫ u in I.a..I.b, D u‖ - T0 L) ≤
      scLam N * max 0 X + scLam N * max 0 Y + scLam N * G
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply max_le
  · exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) hG
  · have hXY : X + Y + G ≤ max 0 X + max 0 Y + G :=
      add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _)) le_rfl
    apply le_trans _ hXY
    dsimp only [X, Y, G]
    linarith only [hbound]

end ChaosF.Proofs
