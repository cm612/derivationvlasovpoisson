module

public import ChaosF.Section7.Proofs.SignedNearSuffixCost
public import ChaosF.Section7.Proofs.SignedNearPrefixCost
public import ChaosF.Section7.Proofs.SignedFullEdgeSplit
public import ChaosF.Section7.Proofs.SignedCubeIntervalMean
public import ChaosF.Section7.Proofs.SignedFixedKernelMeas
public import ChaosF.Section6.Proofs.CoarseTupleKernels

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Repeated-source cost for the actual full restoration edge. On the
overlapping short step the projection cap is used, so only that part
pays a term proportional to the step length times the cap. -/
theorem signed_near_full_cost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (hEnd : L.T'=F.θ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad) (hW : Icc F.α F.θ ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(F.θ-F.α)^2 ≤ 1/4)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (l : ℕ) (hl : 1/scRf N ≤ (2:ℝ)^l)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (x y : Phase) (cap : ℝ) (hcap : 0 ≤ cap) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let q := charge N
    let τ := scTau N
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    let M := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)
    let D := ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
    (∫⁻ z, ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)*
      ENNReal.ofReal (coarseBcap F N L.I.a y z) ∂μ) ≤
      ENNReal.ofReal (q*τ)*volume (Icc F.α L.I.a)*M + D +
      ENNReal.ofReal cap*(ENNReal.ofReal (q*τ)*volume (Icc L.I.a L.I.b) *
        (1+((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8*K*coarseMassK Cf cf))) +
      (ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T')*M + D) := by
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let q := charge N
  let τ := scTau N
  let X := fun z => ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)
  let d := fun t (z : Phase) => ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖)^3)⁻¹
  let A := fun z => ENNReal.ofReal (q*τ*∫ t in Icc F.α L.I.a,d t z)
  let O := fun z => ENNReal.ofReal (q*τ*∫ t in Icc L.I.a L.I.b,d t z)
  let C := fun z => ENNReal.ofReal (q*τ*∫ t in Icc L.I.b L.T',d t z)
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hn (t z) : 0 ≤ d t z := by unfold d; positivity
  have hLb := hL.suffix.trans hL.stop
  have hWA := (Icc_subset_Icc le_rfl hLb).trans hW
  have hWO := (Icc_subset_Icc hL.start hLb).trans hW
  have hWC := (Icc_subset_Icc hL.start hL.stop).trans hW
  have hz (z) : ENNReal.ofReal (coarseBcap F N L.I.a y z) ≤ A z + O z + C z := by
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
    change ENNReal.ofReal (coarseB F N L.I.a y z) = _
    rw [coarseB_symm F N L.I.a y z,signed_full_edge_split L hL h.env.flow ha hW hR z y,← hEnd]
    let a' := q*τ*∫ t in Icc F.α L.I.a,d t z
    let b' := q*τ*∫ t in Icc L.I.a L.I.b,d t z
    let c' := q*τ*∫ t in Icc L.I.b L.T',d t z
    have hain : 0 ≤ a' := mul_nonneg (mul_nonneg hq hτ) (integral_nonneg fun t => hn t z)
    have hbin : 0 ≤ b' := mul_nonneg (mul_nonneg hq hτ) (integral_nonneg fun t => hn t z)
    have hcin : 0 ≤ c' := mul_nonneg (mul_nonneg hq hτ) (integral_nonneg fun t => hn t z)
    rw [mul_add,mul_add]
    change ENNReal.ofReal (a'+b'+c') = ENNReal.ofReal a'+ENNReal.ofReal b'+ENNReal.ofReal c'
    rw [ENNReal.ofReal_add (add_nonneg hain hbin) hcin,ENNReal.ofReal_add hain hbin]
  have hsa : Cf*(L.I.b-F.α)^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (hL.start.trans hL.order))
      (sub_le_sub_right hLb _) 2) hCf).trans hsmall
  have hsc : Cf*(L.T'-L.I.a)^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (hL.order.trans hL.suffix))
      (sub_le_sub hL.stop hL.start) 2) hCf).trans hsmall
  have hA := signed_near_prefix_cost L χ hχ P Bs T pad Cf cf h hL ha hWA hsa he hh hd
    b hb k hk hR hR₁ l hl μ K hK hμ x y cap hcap
  have hC := signed_near_suffix_raw_cost L χ hχ P Bs T pad Cf cf h hL ha hWC hsc he hh hd
    b hb k hk hR hR₁ l hl μ K hK hμ x y cap hcap
  have hO := signed_cube_interval_mean h.env.data h.env.flow ha hL.order hWO (scRf N) (q*τ)
    (by positivity) hR hR₁ l hl y μ K hK hμ
  -- Measurability of the three time pieces is verified using the
  -- reference flow composed with the continuous interval clamps.
  have hM (u v : ℝ) (huv : u≤v) (hwin : Icc u v ⊆ paddedWindow F.E.T pad) :
      Measurable (fun z => ENNReal.ofReal (q*τ*∫ t in Icc u v,d t z)) := by
    let c := fun t : ℝ => max u (min t v)
    have hc (t) : c t∈Icc u v := ⟨le_max_left _ _,max_le huv (min_le_right _ _)⟩
    have hce (t) (ht : t∈Icc u v) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
    have hcm : Continuous c := continuous_const.max (continuous_id.min continuous_const)
    have hφc := visit_flow_continuous_on_clock h.env.flow ha c hcm (fun t => hwin (hc t))
    have hy := (hφc.comp ((continuous_const (y:=y)).prodMk
      (continuous_snd : Continuous (Prod.snd : Phase × ℝ → ℝ)))).fst
    have hg : Measurable (fun p : Phase × ℝ => d (c p.2) p.1) :=
      ((measurable_const.add (hφc.fst.sub hy).norm.measurable).pow_const 3).inv
    have heq : (fun z => ∫ t in Icc u v,d t z) = fun z => ∫ t in Icc u v,d (c t) z := by
      funext z
      exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hce t ht])
    simp_rw [congrFun heq]
    exact ENNReal.measurable_ofReal.comp
      ((hg.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc u v))).measurable.const_mul _)
  have hxm : Measurable X := by
    have hBm : Measurable B :=
      (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
    have hX' := signed_fixed_kernel_meas (F:=F) L h.env.flow ha hWO hL.order B hBm x
    exact ENNReal.measurable_ofReal.comp (measurable_const.min hX'.norm)
  refine (lintegral_mono (fun z => mul_le_mul_of_nonneg_left (hz z) bot_le)).trans ?_
  change (∫⁻ z, X z*(A z+O z+C z) ∂μ) ≤ _
  calc
    _ = ∫⁻ z, (X z*A z+X z*O z)+X z*C z ∂μ := by
      exact lintegral_congr (fun z => by rw [mul_add,mul_add])
    _ ≤ _ := ?_
  have hAm : Measurable (fun z => X z*A z) := hxm.mul (hM F.α L.I.a hL.start
    ((Icc_subset_Icc le_rfl (hL.order.trans hLb)).trans hW))
  have hOm : Measurable (fun z => X z*O z) := hxm.mul (hM L.I.a L.I.b hL.order hWO)
  have hSm : Measurable (fun z => X z*A z+X z*O z) := hAm.add hOm
  rw [lintegral_add_left hSm,lintegral_add_left hAm]
  refine add_le_add (add_le_add hA ?_) hC
  refine (lintegral_mono (fun z => mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)) bot_le)).trans ?_
  rw [lintegral_const_mul _ (hM L.I.a L.I.b hL.order hWO)]
  exact mul_le_mul_of_nonneg_left hO bot_le

end ChaosF.S7
