module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedAdjacentOccupation
public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section7.Proofs.ArrRepeatGrid
public import ChaosF.Section7.Proofs.ArrRepeatFubini
public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # The dyadic mean bound for adjacent visits of one repeated mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S6 S7
open scoped ENNReal

noncomputable def out_o_majorant {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (j : Fin 3) (G J : Finset ℝ) (w : Fin 3 → Phase) : ℝ≥0∞ :=
  let s := L.I.from' b
  (∑ r∈G, ENNReal.ofReal (32*charge N/r^2) *
    signedOcc F.E.φ s (L.I.a-L.I.h) L.I.b (w 0) (4*r) (w 2)) *
  (∑ v∈J, ENNReal.ofReal (8*charge N*scTau N/v^3) *
    signedOcc F.E.φ s L.I.b L.T' (w j) (8*v) (w 2))

private lemma out_o_radius_product {r v : ℝ} (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    (min r v)^3 * (max r v)^2 ≤ r^2 * v^3 := by
  rcases le_total r v with h | h
  · rw [min_eq_left h, max_eq_right h]
    calc
      _ = (r^2 * v^2) * r := by ring
      _ ≤ (r^2 * v^2) * v := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · rw [min_eq_right h, max_eq_left h]
    ring_nf
    exact le_rfl

theorem out_o_repeat_shell {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s a b θ : ℝ} (hs : s ∈ paddedWindow T pad)
    (hab : a ≤ b) (hb : b ≤ θ) (hw : Icc a θ ⊆ paddedWindow T pad)
    (hsmall : Cf * (θ-a)^2 ≤ 1/4) (x y : Phase) (q τ R : ℝ) (hq : 0 ≤ q)
    (ht : 0 ≤ τ) (hR : 0 < R) (G J : Finset ℝ) (hg : ∀ r ∈ G, 0 < r)
    (hj : ∀ v ∈ J, R ≤ v) :
    (∫⁻ z, (∑ r ∈ G, ENNReal.ofReal (32*q/r^2) * signedOcc φ s a b x (4*r) z) *
      (∑ v ∈ J, ENNReal.ofReal (8*q*τ/v^3) * signedOcc φ s b θ y (8*v) z) ∂RepulsiveChaos.markLaw f s) ≤
      ENNReal.ofReal ((G.card : ℝ)*J.card*
        (2^24*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2))*q^2*τ) := by
  let μ := RepulsiveChaos.markLaw f s
  let _ : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw f s := by simp [μ]
  let C := coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2
  have hC : 0 ≤ C := add_nonneg (coarseMassK_nonneg Cf cf hf.C_pos.le) (by
    have := hf.C_pos
    positivity)
  let D := 2^24*C*q^2*τ
  have hD : 0 ≤ D := by unfold D; positivity
  let a₁ (r : ℝ) := 32*q/r^2
  let a₂ (v : ℝ) := 8*q*τ/v^3
  let A (r : ℝ) := signedOcc φ s a b x (4*r)
  let B (v : ℝ) := signedOcc φ s b θ y (8*v)
  let X (r : ℝ) (z : Phase) := ENNReal.ofReal (a₁ r) * A r z
  let Y (v : ℝ) (z : Phase) := ENNReal.ofReal (a₂ v) * B v z
  have hA (r : ℝ) (hr : r ∈ G) : Measurable (A r) :=
    (signed_occ_lintegral hf hφ hs hab ((Icc_subset_Icc le_rfl hb).trans hw)
      x (4*r) (by have := hg r hr; positivity) μ 1 zero_le_one hμ).1
  have hB (v : ℝ) (hv : v ∈ J) : Measurable (B v) :=
    (signed_occ_lintegral hf hφ hs hb ((Icc_subset_Icc hab le_rfl).trans hw)
      y (8*v) (by have := hR.trans_le (hj v hv); positivity) μ 1 zero_le_one hμ).1
  have hm (r : ℝ) (hr : r ∈ G) (v : ℝ) (hv : v ∈ J) : Measurable (fun z => X r z * Y v z) :=
    (measurable_const.mul (hA r hr)).mul (measurable_const.mul (hB v hv))
  have hterm (r : ℝ) (hr : r ∈ G) (v : ℝ) (hv : v ∈ J) :
      (∫⁻ z, X r z * Y v z ∂μ) ≤ ENNReal.ofReal D := by
    have hr₀ := hg r hr
    have hv₀ := hR.trans_le (hj v hv)
    have ha₁ : 0 ≤ a₁ r := by unfold a₁; positivity
    have ha₂ : 0 ≤ a₂ v := by unfold a₂; positivity
    let E := 4*C*(min (4*r) (8*v))^3*(max (4*r) (8*v))^2
    have hE : (∫⁻ z, A r z * B v z ∂μ) ≤ ENNReal.ofReal E := by
      simpa only [A,B,signedOcc,E,mul_one] using
        (signed_adjacent_occupation hf hφ hs hab hb hw hsmall μ 1 zero_le_one hμ
          x y (4*r) (8*v) (by positivity) (by positivity))
    have hEq (z : Phase) : X r z * Y v z = (ENNReal.ofReal (a₁ r * a₂ v)) * (A r z * B v z) := by
      rw [ENNReal.ofReal_mul ha₁]
      unfold X Y
      ac_rfl
    simp_rw [hEq]
    have hAB : Measurable (fun z => A r z * B v z) := (hA r hr).mul (hB v hv)
    rw [lintegral_const_mul _ hAB]
    have hprod : ENNReal.ofReal (a₁ r * a₂ v) * (∫⁻ z, A r z * B v z ∂μ) ≤
        ENNReal.ofReal (a₁ r * a₂ v) * ENNReal.ofReal E := by gcongr
    refine hprod.trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂)]
    apply ENNReal.ofReal_le_ofReal
    calc
      a₁ r * a₂ v * E =
          (a₁ r * a₂ v * (4*C)) * ((min (4*r) (8*v))^3*(max (4*r) (8*v))^2) := by
        unfold E
        ring
      _ ≤ (a₁ r * a₂ v * (4*C)) * ((4*r)^2 * (8*v)^3) :=
        mul_le_mul_of_nonneg_left (out_o_radius_product (by positivity) (by positivity)) (by positivity)
      _ = 8388608*C*q^2*τ := by
        unfold a₁ a₂
        field_simp [hr₀.ne', hv₀.ne']
        ring
      _ ≤ D := by
        unfold D
        have hnum : 8388608*C ≤ (2:ℝ)^24*C := mul_le_mul_of_nonneg_right (by norm_num) hC
        gcongr
  change (∫⁻ z, (∑ r ∈ G, X r z)*(∑ v ∈ J, Y v z) ∂μ) ≤ _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [lintegral_finsetSum G (f := fun r z => ∑ v ∈ J, X r z * Y v z)
    (fun r hr => Finset.measurable_sum _ (fun v hv => hm r hr v hv))]
  refine (Finset.sum_le_sum (fun r hr => show
    (∫⁻ z, ∑ v ∈ J, X r z * Y v z ∂μ) ≤ ∑ _v ∈ J, ENNReal.ofReal D from ?_)).trans_eq ?_
  · rw [lintegral_finsetSum J (f := fun v z => X r z * Y v z) (hm r hr)]
    exact Finset.sum_le_sum fun v hv => hterm r hr v hv
  · rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast J.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast G.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold D C
    ring

private noncomputable def out_o_constant (Cf cf : ℝ) : ℝ :=
  2^24 * (coarseMassK Cf cf + 4096*Cf*RepulsiveChaos.spatialBallConstant^2)

private theorem out_o_constant_nonneg {Cf cf : ℝ} (hC : 0 ≤ Cf) :
    0 ≤ out_o_constant Cf cf := by
  have := coarseMassK_nonneg Cf cf hC
  unfold out_o_constant
  positivity

private theorem out_o_slice {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hs : arr_RepSetup F L b pad Cf cf) (hn : 2 ≤ N)
    (hmid : L.I.b ≤ L.T')
    (hW : Icc (L.I.a-L.I.h) L.T' ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'-(L.I.a-L.I.h))^2 ≤ 1/4)
    (G J : Finset ℝ) (hg : arr_RepGrid N G J) (j : Fin 3) (hj : j ≠ 2) (x y : Phase) :
    (∫⁻ z, out_o_majorant F L b j G J ![x,y,z] ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
      ENNReal.ofReal (4096 * out_o_constant Cf cf * logScale N^2 *
        (charge N^2 * scTau N)) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN.le _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hlen : L.I.a-L.I.h ≤ L.I.b := by linarith [hs.order, hs.hpos]
  have hC := out_o_constant_nonneg (cf:=cf) hs.env.data.C_pos.le
  have hlog : 0 ≤ logScale N := (st_logScale_one hn).trans' zero_le_one
  have hbound (v : Phase) := out_o_repeat_shell hs.env.data hs.env.flow hs.padded
    hlen hmid hW hsmall x v (charge N) (scTau N) (scRf N) hq hτ hR G J hg.past hg.matrix
  have hscalar :
      (G.card:ℝ)*J.card*out_o_constant Cf cf*charge N^2*scTau N ≤
      4096 * out_o_constant Cf cf * logScale N^2 * (charge N^2*scTau N) := by
    calc
      _ ≤ (64*logScale N)*(64*logScale N)*out_o_constant Cf cf*charge N^2*scTau N := by
        gcongr
        · exact hg.card
        · exact hg.card'
      _ = _ := by ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hscalar)
  fin_cases j
  · exact hbound x
  · exact hbound y
  · exact (hj rfl).elim

theorem out_o_repeat_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n≤N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → arr_RepSetup F L b pad Cf cf → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (G J : Finset ℝ), arr_RepGrid N G J → ∀ j : Fin 3, j ≠ 2 →
        Measurable (out_o_majorant F L b j G J) →
        MeasurableSet {w : Fin 2 → Phase | arr_rep_speed F L b (n:=0) (8*logScale N^2) w} →
        (N:ℝ≥0∞)^3 *
          (∫⁻ w in arr_probe_coarse N (n:=1) F (L.I.from' b) L.I.b L.T'
            (arr_rep_speed F L b (n:=1) (8*logScale N^2)),
            out_o_majorant F L b j G J w ∂Measure.pi fun _ : Fin 3 =>
              RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
        ENNReal.ofReal (C*logScale N^10*(N:ℝ)^3*(scTau N*scRf N^2)*
          (charge N^2*scTau N)) := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨n₀,hscale⟩ := cap_small_power (100194*eta) (min (pad/4) (min 1 (1/(36*max 1 Cf))))
    (by norm_num [eta]) (lt_min (by positivity) (lt_min one_pos (by positivity)))
  obtain ⟨K,hK,n₁,hmean⟩ := arr_visit_mean P hP Bs T pad Cf cf
  obtain ⟨n₂,hwin⟩ := arr_probe_window P Bs T pad Cf cf
  let C := 65536*K*(max 0 (out_o_constant Cf cf)+1)
  have hC₀ : 0 ≤ max 0 (out_o_constant Cf cf) := le_max_left _ _
  refine ⟨C, by dsimp [C]; positivity, n₀+n₁+n₂, ?_⟩
  intro F N L b hn h hs hmid hend G J hg j hj hH hspd
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  let V := arr_probe_coarse N (n:=0) F s L.I.b L.T'
    (arr_rep_speed F L b (n:=0) (8*logScale N^2))
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hs.env.data.toDensData s hs.padded).1
  have hp := (hwin F N s (by omega) h).1
  have hV : MeasurableSet V := arr_probe_coarse_meas s P Bs T pad Cf cf h hp _ _ _ hspd
  let U := 2*logScale N^2
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta])
  have hlog := one_le_pow₀ (n:=2) (st_logScale_one h.two)
  have hU : scBf N/4 ≤ U := by dsimp [U]; linarith
  have hVmass : (Measure.pi fun _ : Fin 2 => μ) V ≤
      ENNReal.ofReal (K*scTau N*scRf N^2*U^4) := by
    have hv := hmean F N s L.I.b L.T' (by omega) h U hU
    rw [show 4*U = 8*logScale N^2 by dsimp [U]; ring] at hv
    exact hv
  let A := 4096 * out_o_constant Cf cf * logScale N^2 *
    (charge N^2 * scTau N)
  have hτb : scTau N ≤ min (pad/4) (min 1 (1/(36*max 1 Cf))) := by
    simpa only [scTau,powScale,Int.cast_neg,Int.cast_ofNat,neg_mul] using hscale N (by omega)
  have hτpad := hτb.trans (min_le_left _ _)
  have hτmin := hτb.trans (min_le_right _ _)
  have hτ₁ := hτmin.trans (min_le_left _ _)
  have hCf := h.env.data.C_pos.le
  have hp36 : 0 < 36*max 1 Cf := by positivity
  have htCf : Cf*scTau N ≤ 1/36 := by
    have hm := (le_div_iff₀ hp36).mp (hτmin.trans (min_le_right _ _))
    have hcoef := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Cf)
      (show 0 ≤ scTau N from Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith only [hm,hcoef]
  have hhh : L.I.h ≤ 2*scTau N := by
    linarith only [hs.finish,hs.start,hs.order,h.ok.length]
  have hW : Icc (L.I.a-L.I.h) L.T' ⊆ paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1,hs.start,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  have hlen : L.T'-(L.I.a-L.I.h) ≤ 3*scTau N := by
    linarith only [hend,hs.start,h.ok.length,hhh]
  have hsmall : Cf*(L.T'-(L.I.a-L.I.h))^2 ≤ 1/4 := by
    have hl₀ : 0 ≤ L.T'-(L.I.a-L.I.h) := by linarith [hs.order,hs.hpos]
    have ht₀ : 0 ≤ Cf*scTau N := mul_nonneg hCf (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hprod := mul_le_mul_of_nonneg_left hτ₁ ht₀
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀ hlen 2) hCf
    nlinarith only [htCf,hprod,hsq]
  have hslice := out_o_slice F L b hs h.two hmid hW hsmall G J hg j hj
  have hfub := arr_repeat_fubini μ V hV (out_o_majorant F L b j G J) hH (ENNReal.ofReal A) hslice
  refine (mul_le_mul' le_rfl (hfub.trans (mul_le_mul' le_rfl hVmass))).trans ?_
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN₁) _
  have hh := hs.hpos
  have hC := out_o_constant_nonneg (cf:=cf) hs.env.data.C_pos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^3)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (65536*K*out_o_constant Cf cf) * logScale N^10 * (N:ℝ)^3 *
        (scTau N*scRf N^2) * (charge N^2*scTau N) := by dsimp [A,U]; ring
    _ ≤ _ := by
      have hconst : out_o_constant Cf cf ≤ max 0 (out_o_constant Cf cf) + 1 :=
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      dsimp [C]
      gcongr

end ChaosF.Proofs
