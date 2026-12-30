module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtCost
public import ChaosF.Section7.Proofs.ArrExtFibre
public import ChaosF.Section7.Proofs.ArrExtMatrix
public import ChaosF.Section7.Proofs.ArrExtTube
public import ChaosF.Section7.Proofs.ArrExtRow
public import ChaosF.Section7.Proofs.ArrProbeCoarseMeas
public import ChaosF.Section3.Proofs.SparseCells

/-! # Mean exterior price for a prescribed intermediate mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

private theorem arr_ext_mass_aux (μ : Measure Phase) [IsProbabilityMeasure μ]
    (E : Set (Fin 2 → Phase)) (hE : MeasurableSet E)
    (T : Phase → Phase → ℝ≥0∞) (A : Phase → ℝ≥0∞) (V : Pos → Phase → ℝ≥0∞)
    (H B R D : ℝ≥0∞) (hT : Measurable (Function.uncurry T)) (hA : Measurable A)
    (hV : Measurable (Function.uncurry V)) (hs : ∀ x z, T x z = T z x)
    (hb : (∫⁻ x, A x ∂μ) ≤ B)
    (hr : ∀ x v, (∫⁻ y, T x y ∂μ) ≤ H ∧ (∫⁻ y, T x y ∂μ.withDensity (V v)) ≤ H)
    (hd : ∀ (x : Phase) (v : Pos), let S := {y : Phase | ![x,y] ∈ E};
      μ S ≤ D ∧ (μ.withDensity (V v)) S ≤ D) :
    (∫⁻ z, ∫⁻ w in E, T z (w 0) *
      ((A (w 0) + A z + R*(1+V z.2 (w 0))) + R*(V (w 0).2 (w 1)+V z.2 (w 1)))
      ∂Measure.pi (fun _ : Fin 2 => μ) ∂μ) ≤ D * (H * (B+B+R*4)) := by
  let Q (z x : Phase) := A x + A z + R * (1+V z.2 x)
  have hQ : Measurable (Function.uncurry Q) :=
    ((hA.comp measurable_snd).add (hA.comp measurable_fst)).add
      ((measurable_const.add (hV.comp (measurable_fst.snd.prodMk measurable_snd))).const_mul R)
  calc
    _ ≤ ∫⁻ z, D * (∫⁻ x, T z x * (Q z x + R*(1+1)) ∂μ) ∂μ := by
      apply lintegral_mono
      intro z
      exact arr_ext_fibre μ E hE V D hV hd (T z) (Q z) hT.of_uncurry_left
        hQ.of_uncurry_left z.2 R
    _ = D * (∫⁻ z, ∫⁻ x, T z x * (Q z x + R*(1+1)) ∂μ ∂μ) := by
      have hmeas : Measurable (Function.uncurry fun z x => T z x * (Q z x + R*(1+1))) :=
        hT.mul (hQ.add measurable_const)
      exact lintegral_const_mul D hmeas.lintegral_prod_right
    _ ≤ _ := by
      gcongr
      exact arr_ext_matrix μ T A V H B R hT hA hV hs hb hr

private lemma arr_ext_cost_ofReal {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (A : Phase → ℝ) (hA : ∀ x, 0 ≤ A x) (z : Phase) (w : Fin 2 → Phase) :
    ENNReal.ofReal (arr_ext_cost F L b A z w) =
      ENNReal.ofReal (arr_rep_tw F L b z (w 0)) *
        ((ENNReal.ofReal (A (w 0)) + ENNReal.ofReal (A z) +
          ENNReal.ofReal L.sq * (1 + ENNReal.ofReal (arr_ext_V N z.2 (w 0)))) +
          ENNReal.ofReal L.sq * (ENNReal.ofReal (arr_ext_V N (w 0).2 (w 1)) + ENNReal.ofReal (arr_ext_V N z.2 (w 1)))) := by
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hV := arr_ext_V_nn N
  unfold arr_ext_cost
  rw [ENNReal.ofReal_mul (arr_ext_tw_nn ..),
    ENNReal.ofReal_add (add_nonneg (add_nonneg (hA _) (hA _))
      (mul_nonneg hsq (add_nonneg zero_le_one (hV _ _))))
      (mul_nonneg hsq (add_nonneg (hV _ _) (hV _ _))),
    ENNReal.ofReal_add (add_nonneg (hA _) (hA _)) (mul_nonneg hsq (add_nonneg zero_le_one (hV _ _))),
    ENNReal.ofReal_add (hA _) (hA _), ENNReal.ofReal_mul hsq, ENNReal.ofReal_mul hsq,
    ENNReal.ofReal_add zero_le_one (hV _ _), ENNReal.ofReal_add (hV _ _) (hV _ _),
    ENNReal.ofReal_one]

private lemma arr_ext_mass_algebra {N : ℕ} (hn : 2 ≤ N) (K M D Q : ℝ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) (hQ : 0 ≤ Q) :
    ENNReal.ofReal (K*logScale N^9*scTau N*scRf N^2) *
        (ENNReal.ofReal (M*logScale N^2*charge N*scTau N^2) *
          (ENNReal.ofReal (D*logScale N^3*Q) + ENNReal.ofReal (D*logScale N^3*Q) + ENNReal.ofReal Q*4)) ≤
      ENNReal.ofReal (charge N*((K*M*(2*D+4))*logScale N^14*(scTau N^3*scRf N^2*Q))) := by
  have hL := st_logScale_one hn
  have hL₀ : 0 ≤ logScale N := zero_le_one.trans hL
  have hL₃ := one_le_pow₀ (n := 3) hL
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRf : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hb : 0 ≤ D*logScale N^3*Q := by positivity
  have hc : 0 ≤ K*logScale N^9*scTau N*scRf N^2 := by positivity
  have hd : 0 ≤ M*logScale N^2*charge N*scTau N^2 := by positivity
  have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
  rw [← h4, ← ENNReal.ofReal_mul hQ,
    ← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_add (add_nonneg hb hb) (by positivity),
    ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hsum : D*logScale N^3*Q + D*logScale N^3*Q + Q*4 ≤ (2*D+4)*logScale N^3*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left hL₃ hQ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hd) hc).trans_eq ?_
  ring

theorem arr_ext_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf D : ℝ) (hD : 0<D) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ A : Phase → ℝ, Measurable A → (∀ x, 0 ≤ A x) →
        let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
        (∫⁻ x, ENNReal.ofReal (A x) ∂μ) ≤ ENNReal.ofReal (D*logScale N^3*L.sq) →
        (∫⁻ z, arr_ext_P F L b A z ∂μ) ≤
          ENNReal.ofReal (charge N*(C*logScale N^14*(scTau N^3*scRf N^2*L.sq))) := by
  obtain ⟨K, hK, nk, hTube⟩ := arr_ext_tube P hP Bs T pad Cf cf
  obtain ⟨M, hM, nm, hRow⟩ := arr_ext_row P Bs T pad Cf cf
  obtain ⟨np, hPad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨K*M*(2*D+4), by positivity, nk+nm+np, ?_⟩
  intro F N L b hN h hOk A hAm hA μ hMass
  let s := L.I.from' b
  let E := arr_ext_E F L b
  have hw (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [ht.1,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s (hw s h.mem)).1
  have hpad := (hPad F N s (by omega) h).1
  have hα := hw F.α ⟨le_rfl, h.ok.order⟩
  have hflow := (coarse_reference_transport h.env.data h.env.flow (hw s h.mem) hα).1
  have hspeed : MeasurableSet {w : Fin 2 → Phase | arr_rep_speed F L b (n := 0) (8*logScale N^2) w} :=
    measurableSet_le (((hflow.comp (continuous_apply 0)).sub
      (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
  have hE : MeasurableSet E := arr_probe_coarse_meas s P Bs T pad Cf cf h hpad L.I.b L.T' _ hspeed
  let U (x y : Phase) := ENNReal.ofReal (arr_rep_tw F L b x y)
  let V (v : Pos) (w : Phase) := ENNReal.ofReal (arr_ext_V N v w)
  let A' (x : Phase) := ENNReal.ofReal (A x)
  have hU : Measurable (Function.uncurry U) := ENNReal.measurable_ofReal.comp
    (arr_ext_tw_meas (coarseBC_meas s P Bs T pad Cf cf h hpad).1)
  have hV : Measurable (Function.uncurry V) := ENNReal.measurable_ofReal.comp (arr_ext_V_meas N)
  have hA' : Measurable A' := ENNReal.measurable_ofReal.comp hAm
  have hUs (x z : Phase) : U x z = U z x := congrArg ENNReal.ofReal (arr_ext_tw_symm F L b x z)
  have hr := hRow F N L b (by omega) h hOk
  have hd := hTube F N L b (by omega) h hOk
  have hbound := arr_ext_mass_aux μ E hE U A' V
    (ENNReal.ofReal (M*logScale N^2*charge N*scTau N^2)) (ENNReal.ofReal (D*logScale N^3*L.sq))
    (ENNReal.ofReal L.sq) (ENNReal.ofReal (K*logScale N^9*scTau N*scRf N^2))
    hU hA' hV hUs hMass hr hd
  change (∫⁻ z, arr_ext_P F L b A z ∂μ) ≤ _
  unfold arr_ext_P
  simp_rw [arr_ext_cost_ofReal F L b A hA]
  exact hbound.trans (arr_ext_mass_algebra h.two K M D L.sq hK.le hM.le hD.le (Real.sqrt_nonneg _))

end ChaosF.Proofs
