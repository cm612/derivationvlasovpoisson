module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatErrD1
public import ChaosF.Section7.Proofs.HatErrD6

/-! # hat_error glue (G1): continuity along the flows, the impulse difference of two arrays, the triangle inequality -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- The flow from `s` with a fixed phase `z` is continuous in the time on `[a,b]`. -/
theorem hte_g_flow {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (hI : I.InTime E.T)
    (s : ℝ) (hs : s ∈ Icc I.a I.b) (z : Phase) : ContinuousOn (fun u => E.φ u s z) (Icc I.a I.b) := by
  have hp := hE.data.pad_pos
  have hw (t : ℝ) (ht : t ∈ Icc I.a I.b) : t ∈ paddedWindow E.T pad :=
    ⟨by linarith [hI.start, ht.1, hp], by linarith [hI.stop, ht.2, hp]⟩
  exact hE.flow.joint_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    (fun t ht => ⟨hw t ht, hw s hs, mem_univ _⟩)

/-- The external field along a flow from `s` with a fixed phase `z`, continuous on `[a,b]`. -/
theorem hte_g_field {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (hI : I.InTime E.T)
    (s : ℝ) (hs : s ∈ Icc I.a I.b) (z : Phase) :
    ContinuousOn (fun u => ChaosF.E E.f u (E.φ u s z).1) (Icc I.a I.b) := by
  have hp := hE.data.pad_pos
  have hw (t : ℝ) (ht : t ∈ Icc I.a I.b) : t ∈ paddedWindow E.T pad :=
    ⟨by linarith [hI.start, ht.1, hp], by linarith [hI.stop, ht.2, hp]⟩
  let k := fun t : ℝ => max I.a (min t I.b)
  have hk : Continuous k := by unfold k; fun_prop
  have hkI (t : ℝ) : k t ∈ Icc I.a I.b := ⟨le_max_left _ _, max_le hI.order (min_le_right _ _)⟩
  have hke (t : ℝ) (ht : t ∈ Icc I.a I.b) : k t = t := by
    unfold k; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hfield := dns_reference_clamped_field hE.data k hk (fun t => hw _ (hkI t))
  have hmap : ContinuousOn (fun u => (u, (E.φ u s z).1)) (Icc I.a I.b) :=
    continuous_id.continuousOn.prodMk (hte_g_flow hE I hI s hs z).fst
  have hcomp := hfield.continuousOn.comp hmap (mapsTo_univ _ _)
  refine hcomp.congr ?_
  intro t ht
  simp only [Function.comp_apply, hke t ht]

/-- The relative position `x_{il}` along the flow from `s` of the array `Zt` is continuous on `[a,b]`. -/
theorem hte_g_rel {N : ℕ} {F : Pred} {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (L : Restart N)
    (hI : L.I.InTime F.E.T) (s : ℝ) (hs : s ∈ Icc L.I.a L.I.b) (Zt : Config N) (i l : Fin N) :
    ContinuousOn (fun u => (F.rel s Zt i l u).1) (Icc L.I.a L.I.b) :=
  (hte_g_flow hE L.I hI s hs (Zt i)).fst.sub (hte_g_flow hE L.I hI s hs (Zt l)).fst

/-- The exterior force of the pair `i l` along the flow from `s` is continuous on `[a,b]`. -/
theorem hte_g_out {N : ℕ} {F : Pred} {pad Cf cf : ℝ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hE : F.E.Good pad Cf cf)
    (L : Restart N) (hI : L.I.InTime F.E.T) (hε : 0 < F.E.ε N) (hrr : 0 < rr L) (s : ℝ) (hs : s ∈ Icc L.I.a L.I.b)
    (Zt : Config N) (i l : Fin N) :
    ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zt i l u).1) (Icc L.I.a L.I.b) :=
  (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn (hte_g_rel hE L hI s hs Zt i l)

/-- Triangle inequality for the integrals of `k ‖X - W‖` through an intermediate function `Y`. -/
theorem hte_g_tri {V : Type*} [NormedAddCommGroup V] (a b k : ℝ) (hab : a ≤ b) (hk : 0 ≤ k)
    (X Y W : ℝ → V) (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hW : ContinuousOn W (Icc a b)) :
    ∫ u in a..b, k * ‖X u - W u‖ ≤ (∫ u in a..b, k * ‖X u - Y u‖) + ∫ u in a..b, k * ‖Y u - W u‖ := by
  have i1 : IntervalIntegrable (fun u => k * ‖X u - Y u‖) volume a b :=
    (continuousOn_const.mul (hX.sub hY).norm).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun u => k * ‖Y u - W u‖) volume a b :=
    (continuousOn_const.mul (hY.sub hW).norm).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun u => k * ‖X u - W u‖) volume a b :=
    (continuousOn_const.mul (hX.sub hW).norm).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_mono_on hab i3 (i1.add i2) fun u _ => ?_
  have h := norm_add_le (X u - Y u) (Y u - W u)
  rw [sub_add_sub_cancel] at h
  have h2 : k * ‖X u - W u‖ ≤ k * ‖X u - Y u‖ + k * ‖Y u - W u‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h hk
  exact h2

/-- The impulse of the two-array difference: `jimp` at `(s, Zs)` against `jimp` at `(a, Zt)`, the position part and the
field part, the pair forces compared at the same labels. -/
theorem hte_g_jdiff {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ) {pad Cf cf : ℝ}
    (hχ : RadialCutoff χ) (hE : F.E.Good pad Cf cf) (hI : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hlen : L.I.b - L.I.a ≤ L.I.h) (hε : 0 < F.E.ε N) (hrr : 0 < rr L) (s : ℝ) (hs : s ∈ Icc L.I.a L.I.b)
    (Zs Zt : Config N) (i : Fin N) :
    ‖jimp F L χ s Zs i - jimp F L χ L.I.a Zt i‖ ≤
      (∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L)
          (F.rel s Zs i l u).1 - outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖) +
      ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path s Zs i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1‖ := by
  have hab : L.I.a ≤ L.I.b := hI.order
  have ha : L.I.a ∈ Icc L.I.a L.I.b := ⟨le_rfl, hab⟩
  have hOs (l : Fin N) := hte_g_out χ hχ hE L hI hε hrr s hs Zs i l
  have hOa (l : Fin N) := hte_g_out χ hχ hE L hI hε hrr L.I.a ha Zt i l
  have hEs := hte_g_field hE L.I hI s hs (Zs i)
  have hEa := hte_g_field hE L.I hI L.I.a ha (Zt i)
  have hJ1 : jimp F L χ s Zs i = impulseVec L.I.h L.I.a L.I.b (fun u =>
      charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
        ChaosF.E F.E.f u (F.path s Zs i u).1) := rfl
  have hJ2 : jimp F L χ L.I.a Zt i = impulseVec L.I.h L.I.a L.I.b (fun u =>
      charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a Zt i u).1) := rfl
  have hGc : ContinuousOn (fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel s Zs i l u).1 - ChaosF.E F.E.f u (F.path s Zs i u).1) (Icc L.I.a L.I.b) := by
    refine ContinuousOn.sub ?_ hEs
    exact (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hOs l).const_smul (charge N)
  have hDc : ContinuousOn (fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel L.I.a Zt i l u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1) (Icc L.I.a L.I.b) := by
    refine ContinuousOn.sub ?_ hEa
    exact (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hOa l).const_smul (charge N)
  rw [hJ1, hJ2, hte_impulse_sub _ _ _ _ _ hab hGc hDc hh]
  refine (hte_impulse_norm _ _ _ hh hab hlen _ (hGc.sub hDc)).trans ?_
  have hpt : ∀ u, ‖(charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel s Zs i l u).1 - ChaosF.E F.E.f u (F.path s Zs i u).1) -
      (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a Zt i u).1)‖ ≤
      (∑ l ∈ Finset.univ.erase i, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖) +
      ‖ChaosF.E F.E.f u (F.path s Zs i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1‖ := by
    intro u
    have e : (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
        ChaosF.E F.E.f u (F.path s Zs i u).1) -
        (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zt i u).1) =
        (∑ l ∈ Finset.univ.erase i, charge N • (outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1)) -
        (ChaosF.E F.E.f u (F.path s Zs i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1) := by
      simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (hte_charge_nonneg N)]
  have iK (l : Fin N) : IntervalIntegrable (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel s Zs i l u).1 - outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖) volume L.I.a L.I.b :=
    (continuousOn_const.mul ((hOs l).sub (hOa l)).norm).intervalIntegrable_of_Icc hab
  have iS : IntervalIntegrable (fun u => ∑ l ∈ Finset.univ.erase i, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel s Zs i l u).1 - outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖) volume L.I.a L.I.b :=
    (continuousOn_finsetSum (Finset.univ.erase i) fun l _ =>
      continuousOn_const.mul ((hOs l).sub (hOa l)).norm).intervalIntegrable_of_Icc hab
  have iE : IntervalIntegrable (fun u => ‖ChaosF.E F.E.f u (F.path s Zs i u).1 -
      ChaosF.E F.E.f u (F.path L.I.a Zt i u).1‖) volume L.I.a L.I.b :=
    ((hEs.sub hEa).norm).intervalIntegrable_of_Icc hab
  refine (intervalIntegral.integral_mono_on hab ((hGc.sub hDc).norm.intervalIntegrable_of_Icc hab)
    (iS.add iE) (fun u _ => hpt u)).trans_eq ?_
  rw [intervalIntegral.integral_add iS iE, intervalIntegral.integral_finsetSum (fun l _ => iK l)]

end S7

end ChaosF
