module

public import ChaosF.Section7.Proofs.ArrExtDefs
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section4.Proofs.MissPath
public import Mathlib.Topology.Order.ProjIcc

/-! # Expected exterior impulse on one array -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S7

private theorem arr_ext_mean_congr {N : ℕ} (μ : Measure Phase) (J : Finset (Fin N))
    {a b : ℝ} (g g' : ℝ → Phase → Pos)
    (h : ∀ u ∈ Icc a b, ∀ z, g u z = g' u z) (Z : Config N) :
    sSup ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b) =
      sSup ((fun t => ‖arr_weighted_Z μ J g' a t Z‖) '' Icc a b) := by
  congr 1
  apply Set.image_congr
  intro t ht
  congr 1
  unfold arr_weighted_Z
  apply intervalIntegral.integral_congr
  intro u hu
  have htu : u ∈ Icc a t := by simpa only [uIcc_of_le ht.1] using hu
  have hab : u ∈ Icc a b := ⟨htu.1, htu.2.trans ht.2⟩
  simp_rw [h u hab]

theorem arr_ext_mean (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T →
      charge N ≤ I.h → I.h ≤ 1 → charge N ≤ dPlus I.h N → dPlus I.h N ≤ 1 →
      ∀ (b : Bool) (J : Finset (Fin N)) (x : Phase),
        (∫ Z, arr_ext_A E I b χ J Z x ∂(productLaw E.f (I.from' b) N)) ≤
          C*logScale N^3*Real.sqrt (charge N*I.h) := by
  obtain ⟨C,hC,hreceiver⟩ := arr_weighted_receiver χ hχ T pad Cf cf
  refine ⟨C,hC,?_⟩
  intro N hN E I hE hT ht hqh hh hqd hd b J x
  let s := I.from' b
  let clock (t : ℝ) : ℝ := (projIcc I.a I.b ht.order t).val
  let X (t : ℝ) : Pos := (E.φ (clock t) s x).1
  have hs := miss_from_mem ht b
  have hpad := miss_padded hE ht
  have hc : Continuous clock := continuous_subtypeVal.comp continuous_projIcc
  have hclock (u : ℝ) : clock u ∈ paddedWindow E.T pad :=
    hpad (projIcc I.a I.b ht.order u).property
  have hflow := visit_flow_continuous_on_clock hE.flow (hpad hs) clock hc hclock
  have hX : Continuous X := (hflow.comp (continuous_const.prodMk continuous_id)).fst
  have hmean := hreceiver E hE hT N hN s I.a I.b I.h (dPlus I.h N)
    ht.start ht.order (hT ▸ ht.stop) ht.length hs hqh hh hqd hd X hX J
  let g (u : ℝ) (z : Phase) := charge N •
    outForce χ E.ζ (E.ε N) (dPlus I.h N) (X u - (E.φ u s z).1)
  refine le_trans ?_ hmean.2.2
  apply le_of_eq
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro Z
  apply arr_ext_mean_congr _ J (arr_ext_g E I b χ x) g
  intro u hu z
  have hcu : clock u = u := by simp [clock, Set.projIcc_of_mem _ hu]
  simp [arr_ext_g, g, X, s, hcu]

end ChaosF.Proofs
