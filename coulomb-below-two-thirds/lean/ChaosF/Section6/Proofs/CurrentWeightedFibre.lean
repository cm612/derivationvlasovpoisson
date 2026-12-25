module
public import ChaosF.Section6.Proofs.CurrentImpulseKernel
public import ChaosF.Section6.Proofs.CurrentColourSourceLaw
public import ChaosF.Section6.Proofs.CurrentHatWeightedImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Rewrite the exact centred impulse sum on the source subset. -/
theorem current_impulse_sum_actual {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hr : 0<rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Z : Config N) (J : Finset (Fin N)) (z : Phase) (s : ℝ) (hs : L.I.a≤s)
    (hT : ∀ u∈Icc L.I.a s,u∈Icc 0 F.E.T) :
    (∑ i∈J,currentCenteredImpulse F L χ μ z (Z i) s)=
      ∫ u in L.I.a..s,∑ l∈J,
        (charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (currentMarkPath F L z u-(F.E.φ u L.I.a (Z l)).1) -
        ∫ y,charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (currentMarkPath F L z u-(F.E.φ u L.I.a y).1) ∂μ) := by
  let g := currentImpulseKernel F L χ z
  have hc := current_impulse_kernel_cont L χ hχ P Bs T pad Cf cf hF
  let e := fun p : ℝ×Phase=>((z,p.1),p.2)
  have he : Continuous e := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hgm : Measurable (Function.uncurry g) := (hc.comp he).measurable
  have hgb (u : ℝ) (_ : u∈Icc L.I.a s) (y : Phase) : ‖g u y‖≤charge N*(16/(rCur L)^2) :=
    current_impulse_kernel_cap L χ hχ P Bs T pad Cf cf hF hr z y u
  have hi (k : Fin N) : IntervalIntegrable (fun u=>g u (Z k)-∫ y,g u y ∂μ) volume L.I.a s :=
    arr_weighted_ui_center_integrable g μ hgm hs hgb (Z k)
  change (∑ i∈J,∫ u in L.I.a..s,g u (Z i)-∫ y,g u y ∂μ)=_
  rw [←intervalIntegral.integral_finsetSum (fun i _=>hi i)]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u∈Icc L.I.a s := by rwa [uIcc_of_le hs] at hu
  have hK (y : Phase) : g u y=charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L)
      (currentMarkPath F L z u-(F.E.φ u L.I.a y).1) := by
    unfold g currentImpulseKernel
    rw [show currentMarkPath F L y u=(F.E.φ u L.I.a y).1 from by
      unfold currentMarkPath; rw [RepulsiveChaos.tpClamp_of_mem (hT u hu')]]
  simp_rw [hK]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The weighted current impulse event on a fixed receiver-colour
fibre. All receiver marks and weights are frozen, and the source
coordinates carry their exact independent hatted-law marginal. -/
theorem current_weighted_fibre (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Cw Cμ : ℝ) (hCμ : 1≤ Cμ) :
    ∃ C : ℝ,0< C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),N₀≤ N→ F.Setup L.I.a P Bs T pad Cf cf N→ L.Ok F Λ→
      (charge N≤ L.I.h)→ L.I.h≤1→ charge N≤ rCur L→ rCur L≤1→
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ], μ≤ ENNReal.ofReal Cμ • RepulsiveChaos.markLaw F.E.f L.I.a→
      ∀ (n : ℕ) (z : Fin n→ Phase) (w : Fin n→ℝ) (W B : ℝ),
        (∀ r,0≤ w r)→0≤ B→∑ r,w r≤ W→
        (∀ u∈Icc L.I.a L.I.b,∀ y≥ rCur L,∀ X : Pos,
          ∑ r∈Finset.univ.filter (fun r=>‖currentMarkPath F L (z r) u-X‖≤ y),w r≤ W*y^3+B)→
        (∀ r u,u∈Icc L.I.a L.I.b→∀ u'∈Icc L.I.a L.I.b,
          ‖currentMarkPath F L (z r) u-currentMarkPath F L (z r) u'‖≤ Cw*logScale N^2*|u-u'|)→
        ∀ (p : Fin N→ Prop) [DecidablePred p],∀ t : ℝ,1≤ t→
        (Measure.pi fun _ : {i // ¬p i}=>μ)
        {Y | C*logScale N^m*(W*Real.sqrt (charge N*L.I.h)+
          Real.sqrt (t*(charge N*L.I.h^2*W*(W+B/rCur L)))+
          t*(charge N*L.I.h*(W+B/rCur L^2)))<
          ∑ r,w r*sSup ((fun s=>‖∑ i : {i // ¬p i},currentCenteredImpulse F L χ μ (z r) (Y i) s‖) ''
          Icc L.I.a L.I.b)}≤ ENNReal.ofReal (2*Real.exp (-t)) := by
  obtain ⟨C,hC,m,N₀,hweighted⟩ := current_hat_weighted_impulse χ hχ T pad Cf cf Cw Cμ hCμ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L Λ hN hF hL hqh hh hqr hr₁ μ hprob hμ n z w W B hw hB hW hmass hmod p hp t ht
  let I := Icc L.I.a L.I.b
  let x := fun r t=>currentMarkPath F L (z r) t
  let J : Finset (Fin N) := Finset.univ.filter (fun i=>¬p i)
  let v := currentCenteredImpulse F L χ μ
  let e := fun Z : Config N=>fun i : {i // ¬p i}=>Z i.val
  have he := current_colour_source_law μ p
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0< N by have := hF.two; omega)
  have hr : 0< rCur L := (inv_pos.mpr hNpos).trans_le hqr
  have ha : 0≤ L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤ F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hx (r : Fin n) : Continuous (x r) :=
    (current_mark_path_cont L P Bs T pad Cf cf hF).comp (continuous_const.prodMk continuous_id)
  have H := hweighted F.E hF.env hF.time N hN L.I.a L.I.a L.I.b L.I.h (rCur L)
    ha hL.order (by rwa [←hF.time]) hL.len (left_mem_Icc.mpr hL.order) hqh hh hqr hr₁
    n x w W B hx hw hB hW hmass hmod J t ht μ hμ
  let Cst := C*logScale N^m*(W*Real.sqrt (charge N*L.I.h)+
    Real.sqrt (t*(charge N*L.I.h^2*W*(W+B/rCur L)))+
    t*(charge N*L.I.h*(W+B/rCur L^2)))
  let D := fun Y : {i // ¬p i}→ Phase=>∑ r,w r*sSup ((fun s=>‖∑ i : {i // ¬p i},v (z r) (Y i) s‖) '' I)
  have hd := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  have hDm : Measurable D := by
    unfold D
    apply Finset.measurable_sum
    intro r _
    apply Measurable.const_mul
    apply xv_sup_meas hL.order
    · intro u hu
      exact (Finset.measurable_sum _ (fun i _=>(hd.1 u hu).comp (measurable_const.prodMk (measurable_pi_apply i)))).norm
    · intro Y
      exact (continuousOn_finsetSum _ (fun i _=>hd.2.1 _ _)).norm
  have hbad : MeasurableSet {Y | Cst< D Y} := measurableSet_lt measurable_const hDm
  have hT (u : ℝ) (hu : u∈I) : u∈Icc 0 F.E.T := ⟨ha.trans hu.1,hu.2.trans hb⟩
  have heq (Z : Config N) (r : Fin n) (s : ℝ) (hs : s∈I) :
      (∑ i : {i // ¬p i},v (z r) (e Z i) s)=
      ∫ u in L.I.a..s,∑ l∈J,
        (charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a (Z l)).1) -
        ∫ y,charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a y).1) ∂μ) := by
    have hsum : (∑ i : {i // ¬p i}, v (z r) (e Z i) s)=∑ i∈J,v (z r) (Z i) s := by
      unfold e J
      rw [←Finset.sum_subtype_eq_sum_filter]
      simp
    rw [hsum]
    exact current_impulse_sum_actual L χ hχ P Bs T pad Cf cf hF hr μ Z J (z r) s hs.1
      (fun u hu=>hT u ⟨hu.1,hu.2.trans hs.2⟩)
  have hset : e ⁻¹' {Y | Cst< D Y}={Z | Cst<
      ∑ r,w r*sSup ((fun s=>‖∫ u in L.I.a..s,∑ l∈J,
        (charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a (Z l)).1) -
        ∫ y,charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a y).1) ∂μ)‖) '' I)} := by
    ext Z
    change (Cst< D (e Z)) ↔ _
    have hsup (r : Fin n) :
        ((fun s=>‖∑ i : {i // ¬p i},v (z r) (e Z i) s‖) '' I)=
        ((fun s=>‖∫ u in L.I.a..s,∑ l∈J,
        (charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a (Z l)).1) -
        ∫ y,charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (x r u-(F.E.φ u L.I.a y).1) ∂μ)‖) '' I) :=
      Set.image_congr (fun s hs=>congrArg norm (heq Z r s hs))
    unfold D
    simp_rw [hsup]
    rfl
  change (Measure.pi fun _ : {i // ¬p i}=>μ) {Y | Cst< D Y}≤_
  rw [←he.measure_preimage hbad.nullMeasurableSet,hset]
  exact H

end ChaosF.Proofs
