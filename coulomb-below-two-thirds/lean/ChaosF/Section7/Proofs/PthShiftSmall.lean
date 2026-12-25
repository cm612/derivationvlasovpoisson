module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthUnclipped
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

namespace ChaosF.Proofs
open Set Filter MeasureTheory Finset
open ChaosF.S6 ChaosF.S7
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem pth_shift_zero {F : Pred} {N : ℕ} (L : Restart N) (U : Fin N → ℝ → Pos)
    (Za : Config N) (i j : Fin N) : dzQ F L U Za i j L.I.b = 0 := by
  simp [dzQ, shiftQ]

private theorem pth_shift_kernel {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos}
    (h : IsTrunc Bs R KR) (hR : 0 < R) (x X : Pos) (hx : ‖x - X‖ ≤ 4 * R) :
    ‖KR x - KR X‖ ≤ (125 * max 0 (Bs 1) * ((R + ‖X‖)^3)⁻¹) * ‖x - X‖ := by
  let S := Metric.closedBall X (4 * R)
  have hXS : X ∈ S := by simp [S, Metric.mem_closedBall, hR.le]
  have hxS : x ∈ S := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
  have hbound (y : Pos) (hy : y ∈ S) :
      ‖fderiv ℝ KR y‖ ≤ 125 * max 0 (Bs 1) * ((R + ‖X‖)^3)⁻¹ := by
    have hh := h.bounds 1 y
    rw [norm_iteratedFDeriv_one] at hh
    norm_num at hh
    have hc := guard_inv_cube_compare R hR y X (by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hy)
    calc
      _ ≤ Bs 1 * ((R + ‖y‖)^3)⁻¹ := hh
      _ ≤ max 0 (Bs 1) * ((R + ‖y‖)^3)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 0 (Bs 1) * (125 * ((R + ‖X‖)^3)⁻¹) :=
        mul_le_mul_of_nonneg_left hc (le_max_left _ _)
      _ = _ := by ring
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := KR) (s := S) (fun y _ => h.smooth.differentiable (by simp) y) hbound
    (convex_closedBall X (4 * R)) hXS hxS

private theorem pth_weighted_deriv {f : ℝ → Pos} (hf : Continuous f) (b t : ℝ) :
    HasDerivAt (fun v => ∫ u in b..v, (v - u) • f u) (∫ u in b..t, f u) t := by
  have hg : Continuous (fun u => u • f u) := continuous_id.smul hf
  have ha := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable b t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hb := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable b t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hd := ((hasDerivAt_id t).smul ha).sub hb
  have hd' : HasDerivAt (fun v => v • (∫ u in b..v, f u) - ∫ u in b..v, u • f u)
      (∫ u in b..t, f u) t := by
    change HasDerivAt (fun v => v • (∫ u in b..v, f u) - ∫ u in b..v, u • f u) _ t at hd
    simpa [id_def, add_comm] using hd
  apply hd'.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro v
  simp_rw [sub_smul]
  have hi : IntervalIntegrable (fun u => v • f u) volume b v :=
    ((continuous_const (y := v)).smul hf).intervalIntegrable b v
  rw [intervalIntegral.integral_sub hi (hg.intervalIntegrable b v), intervalIntegral.integral_smul]

/-- The suffix shift and its derivative are controlled by the launch derivative row. -/
theorem pth_shift_orientation {F : Pred} {N : ℕ} (L : Restart N) (Za : Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (hδ : 0 ≤ δ) (hδR : δ ≤ scRf N)
    (hU : ∀ k, ContinuousOn (U k) (Icc L.I.b L.T'))
    (hUb : ∀ k u, u ∈ Icc L.I.b L.T' → ‖U k u‖ ≤ δ) (i j : Fin N) :
    ∃ v : ℝ → Pos, Continuous v ∧ ∀ t ∈ Icc L.I.b L.T',
      HasDerivWithinAt (shiftQ F L U Za i j) (v t) (Icc L.I.b L.T') t ∧
      ‖shiftQ F L U Za i j t‖ ≤ 250 * max 0 (Bs 1) * δ * F.beta L.I.a Za i j ∧
      ‖v t‖ ≤ 250 * max 0 (Bs 1) * δ * F.beta L.I.a Za i j / scTau N := by
  let J := Icc L.I.b L.T'
  let V := (Finset.univ.erase i).erase j
  let x := fun k u => (F.rel L.I.a Za i k u).1
  let d := fun k u => F.KR (x k u + U i u - U k u) - F.KR (x k u)
  let w := fun u => charge N • ∑ k ∈ V, d k u
  have hJ : J ⊆ Icc F.α F.θ := Icc_subset_Icc (hL.start.trans hL.order) hL.stop
  have hx (k : Fin N) : ContinuousOn (x k) J :=
    (guard_rel_cont L.I.a Za P Bs T pad Cf cf h i k).fst.mono hJ
  have hd (k : Fin N) : ContinuousOn (d k) J :=
    (h.ok.trunc.smooth.continuous.comp_continuousOn (((hx k).add (hU i)).sub (hU k))).sub
      (h.ok.trunc.smooth.continuous.comp_continuousOn (hx k))
  have hw : ContinuousOn w J :=
    (show ContinuousOn (fun _ : ℝ => charge N) J from continuousOn_const).smul
      (continuousOn_finsetSum V fun k _ => hd k)
  let f := IccExtend hL.suffix (fun u : J => w u)
  have hf : Continuous f := hw.domRestrict.Icc_extend'
  let v := fun t => ∫ u in L.I.b..t, f u
  have hv : Continuous v := intervalIntegral.continuous_primitive hf.intervalIntegrable L.I.b
  have hq (t : ℝ) (ht : t ∈ J) : shiftQ F L U Za i j t = ∫ u in L.I.b..t, (t - u) • f u := by
    have hsub : uIcc L.I.b t ⊆ J := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    unfold shiftQ
    change charge N • ∑ k ∈ V, (∫ u in L.I.b..t, (t-u) • d k u) = _
    have htime : ContinuousOn (fun u : ℝ => t - u) J :=
      (show ContinuousOn (fun _ : ℝ => t) J from continuousOn_const).sub continuousOn_id
    have hInt (k : Fin N) : IntervalIntegrable (fun u => (t - u) • d k u) volume L.I.b t :=
      (((htime.smul (hd k)).mono hsub)).intervalIntegrable
    rw [← intervalIntegral.integral_finsetSum (fun k _ => hInt k), ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    change charge N • (∑ k ∈ V, (t - u) • d k u) = (t - u) • f u
    rw [show f u = w u from IccExtend_of_mem _ _ (hsub hu)]
    simp only [w, Finset.smul_sum, smul_comm (charge N) (t - u)]
  let B := fun k u => ((scRf N + ‖x k u‖)^3)⁻¹
  let C := 250 * max 0 (Bs 1) * δ
  let m := fun u => (charge N * C) * ∑ k ∈ V, B k u
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm (u : ℝ) : 0 ≤ m u := by dsimp [m, B]; positivity
  have hB (k : Fin N) : IntegrableOn (B k) (Icc L.I.a F.θ) volume :=
    (guard_B_int L.I.a Za P Bs T pad Cf cf h i k hR).mono_set (Icc_subset_Icc h.mem.1 le_rfl)
  have hmi : IntegrableOn m (Icc L.I.a F.θ) volume :=
    (integrable_finsetSum V fun k _ => hB k).const_mul _
  have hnorm (u : ℝ) (hu : u ∈ J) : ‖f u‖ ≤ m u := by
    have hdu (k : Fin N) : ‖d k u‖ ≤ C * B k u := by
      have hshift : (x k u + U i u - U k u) - x k u = U i u - U k u := by abel
      have hclose : ‖(x k u + U i u - U k u) - x k u‖ ≤ 2 * δ := by
        rw [hshift]
        exact (norm_sub_le _ _).trans (by linarith [hUb i u hu, hUb k u hu])
      have hb := pth_shift_kernel h.ok.trunc hR (x k u + U i u - U k u) (x k u)
        (hclose.trans (by linarith))
      exact hb.trans ((mul_le_mul_of_nonneg_left hclose (by positivity)).trans_eq (by unfold C B; ring))
    rw [show f u = w u from IccExtend_of_mem _ _ hu]
    unfold w m
    rw [norm_smul, Real.norm_of_nonneg hcharge]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hdu k)) hcharge).trans_eq ?_
    rw [← Finset.mul_sum]
    dsimp [C]
    ring
  have hmint : (∫ u in Icc L.I.a F.θ, m u) = C * F.beta L.I.a Za i j / scTau N := by
    unfold m Pred.beta
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => hB k)]
    simp_rw [intervalIntegral.integral_of_le h.mem.2, ← integral_Icc_eq_integral_Ioc, ← Finset.mul_sum]
    change charge N * C * (∑ k ∈ V, ∫ u in Icc L.I.a F.θ, B k u) =
      C * (charge N * scTau N * (∑ k ∈ V, ∫ u in Icc L.I.a F.θ, B k u)) / scTau N
    field_simp [hτ.ne']
  refine ⟨v, hv, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · exact (pth_weighted_deriv hf _ t).hasDerivWithinAt.congr (fun u hu => hq u hu) (hq t ht)
  · rw [hq t ht]
    have hh := guard_integral_majorant L.I.a F.θ L.I.b t hL.order ht.1 (ht.2.trans hL.stop)
      (fun u => (t - u) • f u) (fun u => scTau N * m u) (hmi.const_mul _) (fun u => mul_nonneg hτ.le (hm u))
      (fun u hu => by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        have htτ : t - u ≤ scTau N := by linarith [h.mem.1, hL.order, hu.1, ht.2, hL.stop, h.ok.length]
        exact mul_le_mul htτ (hnorm u ⟨hu.1, hu.2.trans ht.2⟩) (norm_nonneg _) hτ.le)
    rw [integral_const_mul, hmint] at hh
    exact hh.trans_eq (by change scTau N * (C * F.beta L.I.a Za i j / scTau N) = _; field_simp [hτ.ne']; ring)
  · have hh := guard_integral_majorant L.I.a F.θ L.I.b t hL.order ht.1 (ht.2.trans hL.stop) f m hmi hm
      (fun u hu => hnorm u ⟨hu.1, hu.2.trans ht.2⟩)
    rwa [hmint] at hh

/-- The variation vanishes at the restart and is small in position and velocity. -/
theorem pth_shift_small (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (_hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ _ c _ S =>
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z false i j →
        dzQ F L U (Z L.I.a) i j L.I.b = 0 ∧ ∃ Q' : ℝ → Pos, Continuous Q' ∧
          ∀ t ∈ Icc L.I.b L.T',
            HasDerivWithinAt (dzQ F L U (Z L.I.a) i j) (Q' t) (Icc L.I.b L.T') t ∧
            ‖dzQ F L U (Z L.I.a) i j t‖ ≤ (N : ℝ) ^ (-c) * scRho N ∧
            ‖Q' t‖ ≤ (N : ℝ) ^ (-c) * scBf N := by
  intro c₀ Cl ml m₁ _hc₀
  refine ⟨0, 1, by norm_num, ?_⟩
  intro K _hK c' _hc'
  refine ⟨1, 0, 0, ?_⟩
  intro κ _hκ Ct _hCt mt _hmt c C₁ m₂ hc
  let K₁ := 250 * max 0 (Bs 1)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  obtain ⟨Ne, he⟩ := pth_exp_small Cf
  obtain ⟨Ns, hs⟩ := pth_scale_small
  obtain ⟨Nc, hcN⟩ := pth_clip_small C₁ m₂ (fun _ => K₁)
  refine ⟨1, c, by norm_num, hc, 0, max Ne (max Ns Nc), ?_⟩
  intro F N L Z U S₀ S hN hsetup hdata i hi j hj _hij hm
  have h := hsetup false
  change F.Setup L.I.a P Bs T pad Cf cf N at h
  have hprof : F.P.Ok := h.prof ▸ hP
  obtain ⟨S', hsub, hcoarse⟩ := (hdata.tests false).coarse
  change F.Coarse L.I.a (Z L.I.a) 20 (C₁ * logScale N ^ m₂) S' at hcoarse
  change 0 < F.mult L.I.a (Z L.I.a) i j at hm
  obtain ⟨hf, hy, hu⟩ := hs N (by omega)
  have hn : 0 < N := by have := h.two; omega
  have hnr : (0 : ℝ) < N := by exact_mod_cast hn
  have hn₁ : 1 ≤ N := by omega
  have hnr₁ : (1 : ℝ) ≤ N := by exact_mod_cast hn₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hnr _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hnr _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hnr _
  have hρR : scRho N ≤ scRf N := by
    unfold scRho scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hnr₁ (by norm_num [eta])
  have hρb : scRho N ≤ scTau N * scBf N := by
    unfold scRho scTau scBf powScale
    rw [← Real.rpow_add hnr]
    exact Real.rpow_le_rpow_of_exponent_le hnr₁ (by norm_num [eta])
  let δ := (N : ℝ) ^ (-c) * scRho N
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδR : δ ≤ scRf N := by
    have hd : (N : ℝ) ^ (-c) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hnr₁ (neg_nonpos.mpr hc.le)).trans_eq (Real.rpow_zero _)
    exact (mul_le_of_le_one_left hρ.le hd).trans hρR
  let M := 2000 * (C₁ * logScale N ^ m₂) / gz 2 N
  have hb (l m : Fin N) (hl : l ∈ S') (hcap :
      ∀ k ∈ (Finset.univ.erase l).erase m, gz 2 N * F.Lrow L.I.a (Z L.I.a) l k < 2) :
      F.beta L.I.a (Z L.I.a) l m ≤ M :=
    (pth_beta_le _ _ P Bs T pad Cf cf h hprof hR hτ l m).trans
      (pth_sum_row hn₁ (fun k _ => pth_Lrow_nonneg _ _ hprof h.ok.order hR hτ l k) hcap
        (pth_min_row _ _ P Bs T pad Cf cf h hprof (he N (by omega)) hf hy hu hcoarse hl m))
  have hcij (k : Fin N) (hk : k ∈ (Finset.univ.erase i).erase j) := (pth_mult_row hprof hm hk).1
  have hcji (k : Fin N) (hk : k ∈ (Finset.univ.erase j).erase i) :
      gz 2 N * F.Lrow L.I.a (Z L.I.a) j k < 2 := by
    have hk' : k ∈ (Finset.univ.erase i).erase j := by
      rcases Finset.mem_erase.mp hk with ⟨hki, hk⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hk, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    exact (pth_mult_row hprof hm hk').2
  have hbi := hb i j (hsub hi) hcij
  have hbj := hb j i (hsub hj) hcji
  have hb₀ : 0 ≤ F.beta L.I.a (Z L.I.a) i j := by
    unfold Pred.beta
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (by unfold charge; positivity)
      (intervalIntegral.integral_nonneg h.mem.2 fun u _ => by positivity))
  have hM : 0 ≤ M := hb₀.trans hbi
  let g := (N : ℝ) ^ (eta / 50)
  have hg : 1 ≤ g := by
    dsimp [g]
    exact Real.one_le_rpow hnr₁ (by norm_num [eta])
  have hg₂ : gz 2 N = g ^ 2 := by
    unfold gz g
    rw [← Real.rpow_mul_natCast hnr.le]
    congr 1
    push_cast
    ring
  have hsmall := hcN N (by omega)
  change g * (2000 * (C₁ * logScale N ^ m₂) / g ^ 2 +
    2 * ((g⁻¹) ^ 3 + max 0 K₁ * (2000 * (C₁ * logScale N ^ m₂) / g ^ 2))) ≤ 1 at hsmall
  rw [← hg₂, max_eq_right hK₁] at hsmall
  change g * (M + 2 * ((g⁻¹)^3 + K₁ * M)) ≤ 1 at hsmall
  have hMsmall : 2 * K₁ * M ≤ 1 := by
    have hx : 0 ≤ M + 2 * ((g⁻¹)^3 + K₁*M) := by positivity
    have hh := (mul_le_mul_of_nonneg_right hg hx).trans hsmall
    rw [one_mul] at hh
    linarith [show 0 ≤ (g⁻¹)^3 by positivity]
  obtain ⟨vi, hvi, hVi⟩ := pth_shift_orientation L (Z L.I.a) U P Bs T pad Cf cf h hdata.ok
    hR hτ hδ hδR hdata.vary_cont hdata.vary i j
  obtain ⟨vj, hvj, hVj⟩ := pth_shift_orientation L (Z L.I.a) U P Bs T pad Cf cf h hdata.ok
    hR hτ hδ hδR hdata.vary_cont hdata.vary j i
  refine ⟨pth_shift_zero L U _ i j, (fun t => vi t - vj t), hvi.sub hvj, ?_⟩
  intro t ht
  obtain ⟨hdi, hpi, hwi⟩ := hVi t ht
  obtain ⟨hdj, hpj, hwj⟩ := hVj t ht
  have hβsum : K₁ * δ * (F.beta L.I.a (Z L.I.a) i j + F.beta L.I.a (Z L.I.a) j i) ≤ δ := by
    calc
      _ ≤ K₁ * δ * (M + M) := mul_le_mul_of_nonneg_left (add_le_add hbi hbj) (by positivity)
      _ = (2 * K₁ * M) * δ := by ring
      _ ≤ δ := mul_le_of_le_one_left hδ hMsmall
  refine ⟨hdi.sub hdj, ?_, ?_⟩
  · unfold dzQ
    exact (norm_sub_le _ _).trans ((add_le_add hpi hpj).trans (by
      change K₁ * δ * _ + K₁ * δ * _ ≤ δ
      simpa only [mul_add] using hβsum))
  · refine (norm_sub_le _ _).trans ((add_le_add hwi hwj).trans ?_)
    change K₁ * δ * _ / scTau N + K₁ * δ * _ / scTau N ≤ (N : ℝ) ^ (-c) * scBf N
    rw [← add_div, ← mul_add]
    apply (div_le_iff₀ hτ).mpr
    exact hβsum.trans ((mul_le_mul_of_nonneg_left hρb (by positivity)).trans_eq (by ring))


end ChaosF.Proofs
