module

public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.PointwisePairCosts

/-! # hat_error (E) pieces: the Duhamel offset against `J^s` (see hatbrief, job H4) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- Norm of an impulse: the position part is weighted by `(t-u)/h ∈ [0,1]`. -/
theorem hte_impulse_norm (h a b : ℝ) (hh : 0 < h) (hab : a ≤ b) (hlen : b - a ≤ h) (X : ℝ → Pos)
    (hX : ContinuousOn X (Icc a b)) : ‖impulseVec h a b X‖ ≤ ∫ u in a..b, ‖X u‖ := by
  have hw : ContinuousOn (fun u : ℝ => (b - u) / h) (Icc a b) :=
    ((continuousOn_const.sub continuousOn_id).div_const h)
  have hI1 : IntervalIntegrable (fun u => ‖X u‖) volume a b :=
    (hX.norm).intervalIntegrable_of_Icc hab
  have hI2 : IntervalIntegrable (fun u => ‖((b - u) / h) • X u‖) volume a b :=
    ((hw.smul hX).norm).intervalIntegrable_of_Icc hab
  have hwb : ∀ u ∈ Icc a b, 0 ≤ (b - u) / h ∧ (b - u) / h ≤ 1 := by
    intro u hu
    refine ⟨div_nonneg (by linarith [hu.2]) hh.le, (div_le_one hh).2 ?_⟩
    linarith [hu.1]
  have hpt : ∀ u ∈ Icc a b, ‖((b - u) / h) • X u‖ ≤ ‖X u‖ := by
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwb u hu).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hwb u hu).2
  unfold impulseVec
  rw [Prod.norm_def]
  apply max_le
  · calc ‖∫ u in a..b, ((b - u) / h) • X u‖ ≤ ∫ u in a..b, ‖((b - u) / h) • X u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ u in a..b, ‖X u‖ :=
          intervalIntegral.integral_mono_on hab hI2 hI1 fun u hu => hpt u hu
  · exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Difference of two impulses is the impulse of the difference (continuous data on `[a,b]`). -/
theorem hte_impulse_sub (h a b : ℝ) (G D : ℝ → Pos) (hab : a ≤ b) (hG : ContinuousOn G (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hh : 0 < h) :
    impulseVec h a b G - impulseVec h a b D = impulseVec h a b (fun u => G u - D u) := by
  have hw : ContinuousOn (fun u : ℝ => (b - u) / h) (Icc a b) :=
    ((continuousOn_const.sub continuousOn_id).div_const h)
  have i1 : IntervalIntegrable (fun u => ((b - u) / h) • G u) volume a b :=
    ((hw.smul hG)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun u => ((b - u) / h) • D u) volume a b :=
    ((hw.smul hD)).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable G volume a b := hG.intervalIntegrable_of_Icc hab
  have i4 : IntervalIntegrable D volume a b := hD.intervalIntegrable_of_Icc hab
  unfold impulseVec
  rw [Prod.mk_sub_mk, ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub i3 i4]
  simp only [smul_sub]

/-- (A) The offset `hteE` minus `jimp` at `s = from' back` is the impulse of the difference of the forces. -/
theorem hte_id {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ) {pad Cf cf : ℝ}
    (hχ : RadialCutoff χ) (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z) (hN : 2 ≤ N)
    (hI : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hlen : L.I.b - L.I.a ≤ L.I.h)
    (hε : 0 < F.E.ε N) (hrr : 0 < rr L) (i : Fin N) (back : Bool) :
    ‖hteE F L Z i - jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ ≤
      (∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖) +
      ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ := by
  have hab : L.I.a ≤ L.I.b := hI.order
  have hsd := pointwise_dev_identity hE hN L.I hI hh Z hsol false i
  have hH : hteE F L Z i = impulseVec L.I.h L.I.a L.I.b (fun u =>
      (∑ k ∈ Finset.univ.erase i, charge N • F.E.K N ((Z u i).1 - (Z u k).1)) -
        ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) := hsd
  have hJ : jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i = impulseVec L.I.h L.I.a L.I.b (fun u =>
      charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
          (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1) := rfl
  have hp := hE.data.pad_pos
  have hwin : ∀ u ∈ Icc L.I.a L.I.b, u ∈ paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [hI.start, hu.1], by linarith [hI.stop, hu.2]⟩
  -- continuity of the kernels, the marks and the fields on the step
  have hKc (l : Fin N) : ContinuousOn (fun u => F.E.K N ((Z u i).1 - (Z u l).1)) (Icc L.I.a L.I.b) :=
    (pointwise_pair_cont hE hN L.I hI Z hsol false i l).1
  have hOc (l : Fin N) : ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1) (Icc L.I.a L.I.b) := by
    have hm : ContinuousOn (fun u => (L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) (Icc L.I.a L.I.b) :=
      ((pointwise_mark_cont hE L.I hI Z hsol back i).2.fst).sub
        ((pointwise_mark_cont hE L.I hI Z hsol back l).2.fst)
    exact (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn hm
  have hEa : ContinuousOn (fun u => ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) (Icc L.I.a L.I.b) :=
    pointwise_field_cont hE L.I hI false Z i
  have hEs : ContinuousOn (fun u => ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1)
      (Icc L.I.a L.I.b) :=
    pointwise_field_cont hE L.I hI back Z i
  have hGc : ContinuousOn (fun u => (∑ k ∈ Finset.univ.erase i, charge N • F.E.K N ((Z u i).1 - (Z u k).1)) -
      ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) (Icc L.I.a L.I.b) := by
    refine ContinuousOn.sub ?_ hEa
    exact (continuousOn_finsetSum (Finset.univ.erase i) fun k _ => (hKc k).const_smul (charge N))
  have hDc : ContinuousOn (fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1) (Icc L.I.a L.I.b) := by
    refine ContinuousOn.sub ?_ hEs
    exact (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hOc l).const_smul (charge N)
  rw [hH, hJ, hte_impulse_sub _ _ _ _ _ hab hGc hDc hh]
  refine (hte_impulse_norm _ _ _ hh hab hlen _ (hGc.sub hDc)).trans ?_
  -- pointwise bound of the difference
  have hpt : ∀ u, ‖(∑ k ∈ Finset.univ.erase i, charge N • F.E.K N ((Z u i).1 - (Z u k).1)) -
      ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
      (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
          (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1)‖ ≤
      (∑ l ∈ Finset.univ.erase i, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖) +
      ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ := by
    intro u
    have e : (∑ k ∈ Finset.univ.erase i, charge N • F.E.K N ((Z u i).1 - (Z u k).1)) -
        ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
          (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1 -
          ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1) =
        (∑ l ∈ Finset.univ.erase i, charge N • (F.E.K N ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1)) -
        (ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
          ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1) := by
      simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (hte_charge_nonneg N)]
  have iK (l : Fin N) : IntervalIntegrable (fun u => charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖)
      volume L.I.a L.I.b :=
    (continuousOn_const.mul ((hKc l).sub (hOc l)).norm).intervalIntegrable_of_Icc hab
  have iS : IntervalIntegrable (fun u => ∑ l ∈ Finset.univ.erase i, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖)
      volume L.I.a L.I.b :=
    (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => continuousOn_const.mul ((hKc l).sub (hOc l)).norm).intervalIntegrable_of_Icc hab
  have iE : IntervalIntegrable (fun u => ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
      ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖) volume L.I.a L.I.b :=
    ((hEa.sub hEs).norm).intervalIntegrable_of_Icc hab
  refine (intervalIntegral.integral_mono_on hab ((hGc.sub hDc).norm.intervalIntegrable_of_Icc hab)
    (iS.add iE) (fun u _ => hpt u)).trans_eq ?_
  rw [intervalIntegral.integral_add iS iE, intervalIntegral.integral_finsetSum (fun l _ => iK l)]

end S7

end ChaosF
