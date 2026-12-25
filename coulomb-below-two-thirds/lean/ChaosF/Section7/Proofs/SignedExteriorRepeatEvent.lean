module
public import ChaosF.Section7.Proofs.SignedMixedRetainedTreeEvents
public import ChaosF.Section7.Proofs.SignedMixedConditionalMoments
public import ChaosF.Section7.Proofs.SignedMixedCapsLog
public import ChaosF.Section7.Proofs.SignedExteriorCentralMoments
public import ChaosF.Section7.Proofs.SignedFullMixedCapsLog
public import ChaosF.Section7.Proofs.SignedExteriorRoots
public import ChaosF.Section7.Proofs.SignedRestorationMixedRates
public import ChaosF.Section7.Proofs.SignedNearImpulseSymmetry
public import ChaosF.Section7.Proofs.SignedRepeatedMomentReal

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 2100000 in
/-- Physical repeated-source costs on the exterior five-label tree. -/
theorem signed_exterior_repeat_event (T pad Cf cf A K Dg : ℝ)
    (hCf : 0 ≤ Cf) (hA₀ : 0<A) (hK : 0 ≤ K) (hDg : 0 ≤ Dg) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ) (hΛ : 0  ≤  Λ)
    (hpad : scTau N  ≤  pad/2) (hA : 0 < A) (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.T'+δ) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'+δ-L.I.a)^2  ≤  1/4)
    (hτsmall : Cf*scTau N^2  ≤  1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N)  ≤  (4*scUv N)/4)
    (hδ : 0 < δ) (hδR : 2*(logScale N^2+Cf*(L.T'+δ-L.I.a))*δ  ≤  A*scRf N)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L  ≤  b) (k : ℕ) (hk : b/rr L  ≤  (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N  ≤  1) (l : ℕ) (hl : 1/scRf N  ≤  (2:ℝ)^l)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hμ : μ  ≤  ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (hOuter : L.Outer) (hEnd : L.T'=F.θ)
    (hFull : Icc F.α F.θ ⊆ paddedWindow F.E.T pad) (hFullSmall : Cf*(F.θ-F.α)^2 ≤ 1/4)
    (attach : Bool) (hb₀ : b ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hk' : (k:ℝ)+1 ≤ Dg*logScale N) (hl' : (l:ℝ)+1 ≤ Dg*logScale N)
    (hδ' : A*scRf N/δ ≤ Dg*logScale N^2),
    let Bp := charge N/scRf N^2
    let W := (N:ℝ)*scTau N^5*ff N
    (n:ℝ)*Λ^4*scGam N^2*Bp ≤ W →
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let X := fun x y => signedKernelImpulse F L B x y
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ ≤ 25*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
      let w := signedExteriorBase (F:=F) L A Z S attach
      ∀ (r s : Fin 5), (r=0 ∨ r=4) → r≠s →
        Bp*(∑ t∈I, w t*min (T0 L) ‖X (Z (t r)) (Z (t s))‖) ≤
          C₀*logScale N^12*W*L.sq := by
  obtain ⟨U₁,hU₁,hCaps⟩ := signed_mixed_caps_log A K Cf cf Dg hA₀ hK hCf hDg
  obtain ⟨U₂,hU₂,hFullCaps⟩ := signed_full_mixed_caps_log K Cf cf Dg hK hCf hDg
  let U := U₁+U₂
  have hU : 0<U := by unfold U; positivity
  refine ⟨4*Real.exp 1*U^4+50,by positivity,?_⟩
  intro F N L χ hχ P Bs h Λ δ hL hΛ hpad hA ha hW hsmall hτsmall hscale
    hδ hδR he hh hd b hb k hk hR hR₁ l hl μ hprob hμ hOuter hEnd hFull hFullSmall attach hb₀ n hn hk' hl' hδ'
  dsimp only
  intro hBudget
  let q := charge N
  let τ := scTau N
  let R := scRf N
  let ℓ := logScale N
  let Bp := q/R^2
  let W := (N:ℝ)*τ^5*ff N
  let p := T0 L
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let X := signedKernelImpulse F L B
  let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
  let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
  let Bc := fun x y => ENNReal.ofReal (coarseBcap F N L.I.a x y)
  let Xe := fun x y => ENNReal.ofReal (min p ‖X x y‖)
  let D := U*ℓ^3
  let M := D^4*(q^3*τ^5*R^4+p*q^2*τ^5*R^4*L.I.h)
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hBp : 0 ≤ Bp := by unfold Bp; positivity
  have hW₀ : 0 ≤ W := by unfold W ff scTau scRf powScale; positivity
  have hM : 0 ≤ M := by have hh₀ := hh.le; unfold M; positivity
  have hW' : Icc L.I.a L.T' ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc le_rfl (by linarith : L.T'≤L.T'+δ)).trans hW
  have hWb := (Icc_subset_Icc le_rfl hL.suffix).trans hW'
  have hWc := (Icc_subset_Icc hL.order le_rfl).trans hW'
  have hBm : Measurable B := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
  have hXm : Measurable (Function.uncurry X) :=
    signed_kernel_impulse_meas L h.env.flow ha hWb hL.order B hBm
  have hXe : Measurable (Function.uncurry Xe) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min hXm.norm)
  have hJm := signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hWc
  have hHm := signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL)
  have hXeS (x y) : Xe x y=Xe y x := by
    unfold Xe X B
    rw [signed_near_impulse_norm_symm L χ b x y]
  have hb₁ : 0 ≤ b := by linarith
  obtain ⟨hv,hu,hj,hs⟩ := hCaps L h.two hOuter hL b δ hb₁ hb₀ hδ k l hk' hl' hδ'
  obtain ⟨hJ₁,hH₁,hJV,hHU⟩ := signed_mixed_conditional_moments L χ hχ P Bs T pad Cf cf A h hL hpad hA ha
    hW hsmall hτsmall hscale hδ hδR he hh hd b hb k hk hR hR₁ l hl μ K hK hμ p hp
  have hBcM : Measurable (Function.uncurry (coarseBcap F N L.I.a)) :=
    signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL) .full
  have hB₁ (x : Phase) : ∫⁻ z,Bc x z ∂μ ≤ ENNReal.ofReal (signedEdgeCost N A K Cf cf .suffix) :=
    signed_edge_kernel_mean L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL)
      hτsmall hscale hA.le μ K hK hμ .full x
  let Zc := ENNReal.ofReal ((U₂*ℓ^3)*(q^2*τ+p*q*τ*L.I.h))
  have hBW (x y : Phase) : ∫⁻ z,Bc x z*Xe y z ∂μ ≤ Zc := by
    have hraw := (signed_near_full_cost L χ hχ P Bs T pad Cf cf h hL hEnd ha hFull hFullSmall
      he hh hd b hb k hk hR hR₁ l hl μ K hK hμ y x p hp).trans
        (hFullCaps L P Bs T pad h hOuter hL b p hb₁ hb₀ hp k l hk' hl')
    refine (le_of_eq (lintegral_congr (fun z => ?_))).trans hraw
    exact mul_comm _ _
  have hD₁ : U₁*ℓ^3 ≤ D := by unfold D U; gcongr; linarith
  have hD₂ : U₂*ℓ^3 ≤ D := by unfold D U; gcongr; linarith
  let ι := {rs : Fin 5 × Fin 5 // (rs.1=0 ∨ rs.1=4) ∧ rs.1≠rs.2}
  let g := fun (rs : ι) (z : Fin 5 → Phase) => min p ‖X (z rs.1.1) (z rs.1.2)‖
  let parent := signedExteriorParent attach false
  let kind := signedExteriorKind false
  let swap := signedExteriorSwap false
  let f := fun z : Fin 5 → Phase => signedSuffixVisitKernel F L A (z 0) (z 1) *
    signedSuffixVisitKernel F L A (z 2) (z 3) * signedSuffixH F L (z 0) (z 4) *
    coarseBcap F N L.I.a (z (if attach then 1 else 0)) (z 2)
  have hgm (rs : ι) : Measurable (g rs) := by
    apply measurable_const.min
    change Measurable ((fun z : Phase×Phase => ‖Function.uncurry X z‖) ∘
      fun z : Fin 5 → Phase => (z rs.1.1,z rs.1.2))
    exact hXm.norm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hgc (rs : ι) (z : Fin 5 → Phase) : 0 ≤ g rs z ∧ g rs z ≤ p :=
    ⟨le_min hp (norm_nonneg _),min_le_left _ _⟩
  have hPair (i j : Fin 5) : Measurable (fun z : Fin 5 → Phase => (z i,z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hJ' (i j : Fin 5) : Measurable (fun z : Fin 5 → Phase => signedSuffixVisitKernel F L A (z i) (z j)) := by
    change Measurable (Function.uncurry (signedSuffixVisitKernel F L A) ∘ (fun z : Fin 5 → Phase => (z i,z j)))
    exact hJm.comp (hPair i j)
  have hH' : Measurable (fun z : Fin 5 → Phase => signedSuffixH F L (z 0) (z 4)) := by
    change Measurable (Function.uncurry (signedSuffixH F L) ∘ (fun z : Fin 5 → Phase => (z 0,z 4)))
    exact hHm.comp (hPair 0 4)
  have hB' : Measurable (fun z : Fin 5 → Phase => coarseBcap F N L.I.a (z (if attach then 1 else 0)) (z 2)) := by
    change Measurable (Function.uncurry (coarseBcap F N L.I.a) ∘
      (fun z : Fin 5 → Phase => (z (if attach then 1 else 0),z 2)))
    exact hBcM.comp (hPair _ _)
  have hfm : Measurable f := (((hJ' 0 1).mul (hJ' 2 3)).mul hH').mul hB'
  have hfc (z : Fin 5 → Phase) : 0 ≤ f z ∧ f z ≤ 1 := by
    have hj₀ (i j : Fin 5) : 0 ≤ signedSuffixVisitKernel F L A (z i) (z j) ∧ signedSuffixVisitKernel F L A (z i) (z j) ≤ 1 := by
      unfold signedSuffixVisitKernel
      split_ifs <;> norm_num
    have hH₀ := signed_edge_kernel_cap F L A Cf .suffix (z 0) (z 4)
    have hB₀ := signed_edge_kernel_cap F L A Cf .full (z (if attach then 1 else 0)) (z 2)
    change 0 ≤ f z ∧ f z ≤ 1
    unfold f
    exact ⟨by exact mul_nonneg (mul_nonneg (mul_nonneg (hj₀ 0 1).1 (hj₀ 2 3).1) hH₀.1) hB₀.1,
      mul_le_of_le_one_left hB₀.1 (mul_le_of_le_one_left hH₀.1
        (mul_le_of_le_one_left (hj₀ 2 3).1 (hj₀ 0 1).2 |>.trans (hj₀ 2 3).2) |>.trans hH₀.2)
        |>.trans hB₀.2⟩
  have hMoment (rs : ι) : (∫ z, f z*g rs z ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ M := by
    have hJm' := ENNReal.measurable_ofReal.comp hJm
    have hHm' := ENNReal.measurable_ofReal.comp hHm
    have hBm' := ENNReal.measurable_ofReal.comp hBcM
    let j := ENNReal.ofReal (D*τ*R^2)
    let b₀ := ENNReal.ofReal (D*q*τ^2)
    let v₀ := ENNReal.ofReal (D*q*R^2)
    let u₁ := ENNReal.ofReal (D*q^2*τ)
    have hj' (x : Phase) : ∫⁻ z,J x z ∂μ ≤ j :=
      (hJ₁ x).trans (hj.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    have hh' (x : Phase) : ∫⁻ z,H x z ∂μ ≤ b₀ :=
      (hH₁ x).trans (hs.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    have hb' (x : Phase) : ∫⁻ z,Bc x z ∂μ ≤ b₀ :=
      (hB₁ x).trans (hs.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    have hv' (x y : Phase) : ∫⁻ z,J x z*Xe y z ∂μ ≤ v₀ :=
      (hJV x y).trans (hv.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    have hu' (x y : Phase) : ∫⁻ z,H x z*Xe y z ∂μ ≤ u₁ :=
      (hHU x y).trans (hu.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    have hL₂ : (∫⁻ z : Fin 5 → Phase,
        J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*Bc (z (if attach then 1 else 0)) (z 2)*
          Xe (z rs.1.1) (z rs.1.2) ∂(Measure.pi fun _ : Fin 5 => μ)) ≤
        max (j*b₀*b₀*v₀) (max (j*j*b₀*u₁) (j*j*b₀*Zc)) := by
      rcases rs with ⟨⟨r,s⟩,hr,hrs⟩
      change (∫⁻ z : Fin 5 → Phase,
        J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*Bc (z (if attach then 1 else 0)) (z 2)*
          Xe (z r) (z s) ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ _
      change (r=0 ∨ r=4) at hr
      change r≠s at hrs
      rcases hr with hr|hr
      · rw [hr]
        exact signed_exterior_central_moments μ J H Bc Xe hJm' hBm' hHm' hXe hXeS
          j b₀ b₀ v₀ u₁ Zc hj' hh' hb' hv' hu' hBW attach s (Ne.symm (hr ▸ hrs))
      · rw [hr]
        exact (signed_exterior_far_leaf_moment μ J H Bc Xe hJm' hBm' hHm' hXe hXeS
          j b₀ u₁ hj' hb' hu' attach 4 s (hr ▸ hrs) (Or.inl rfl)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
    have hBound := hL₂.trans (signed_restoration_edge_products D q τ R p L.I.h hD hq hτ hR.le hp hh.le
      j b₀ v₀ u₁ Zc le_rfl le_rfl le_rfl le_rfl
      (ENNReal.ofReal_le_ofReal (by gcongr))).2
    have hEnn : (∫⁻ z, ENNReal.ofReal (f z*g rs z) ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ ENNReal.ofReal M := by
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans hBound
      change ENNReal.ofReal (f z*g rs z) = J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*
        Bc (z (if attach then 1 else 0)) (z 2)*Xe (z rs.1.1) (z rs.1.2)
      rw [ENNReal.ofReal_mul (hfc z).1]
      have hV (i j : Fin 5) : 0 ≤ signedSuffixVisitKernel F L A (z i) (z j) := by
        unfold signedSuffixVisitKernel
        split_ifs <;> norm_num
      have hH₀ := signed_suffixH_nonneg F L (z 0) (z 4)
      unfold f
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hV 0 1) (hV 2 3)) hH₀),
        ENNReal.ofReal_mul (mul_nonneg (hV 0 1) (hV 2 3)), ENNReal.ofReal_mul (hV 0 1)]
    have ht := signed_repeated_moment_real (Measure.pi fun _ : Fin 5 => μ) (fun z => f z*g rs z)
      (hfm.mul (hgm rs)) p hp
      (fun z => ⟨mul_nonneg (hfc z).1 (hgc rs z).1,
        (mul_le_of_le_one_left (hgc rs z).1 (hfc z).2).trans (hgc rs z).2⟩)
      (ENNReal.ofReal M) ENNReal.ofReal_ne_top hEnn
    simpa only [ENNReal.toReal_ofReal hM] using ht
  have hMoment' (rs : ι) : (∫ z, (∏ j : Fin 4, signedMixedEdge F L A Cf (kind j) (z (parent j)) (z j.succ))*
      g rs z ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ M := by
    refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_)))).trans (hMoment rs)
    rw [Fin.prod_univ_four]
    cases attach
    · change signedSuffixVisitKernel F L A (z 0) (z 1)*coarseBcap F N L.I.a (z 0) (z 2)*
        signedSuffixVisitKernel F L A (z 2) (z 3)*signedSuffixH F L (z 0) (z 4)*g rs z = f z*g rs z
      unfold f
      simp only [Bool.false_eq_true,if_false]
      ac_rfl
    · change signedSuffixVisitKernel F L A (z 0) (z 1)*coarseBcap F N L.I.a (z 1) (z 2)*
        signedSuffixVisitKernel F L A (z 2) (z 3)*signedSuffixH F L (z 0) (z 4)*g rs z = f z*g rs z
      unfold f
      simp only [if_true]
      ac_rfl
  obtain ⟨G,hG,hGP,hGB⟩ := signed_mixed_retained_tree_events L P Bs T pad Cf cf A Λ h hL hpad hA.le hΛ
    ha hWc μ n hn parent (signed_exterior_parent_order attach false) kind swap g hgm p M hp hM hgc hMoment'
  have hCard : Fintype.card ι ≤ 25 := by
    have hcard := Fintype.card_le_of_injective (f:= (Subtype.val : ι → Fin 5 × Fin 5)) Subtype.val_injective
    simpa only [Fintype.card_prod,Fintype.card_fin] using hcard
  refine ⟨G,hG,hGP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) bot_le),?_⟩
  intro Z hZ S hS r s hr hrs
  let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
  let w := signedExteriorBase (F:=F) L A Z S attach
  have hRaw := hGB Z hZ S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) ⟨(r,s),hr,hrs⟩
  have hR' : (∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖) ≤
      2*Real.exp 1*((N:ℝ)^5*M)+50*((n:ℝ)*Λ^4*p) := by
    convert hRaw using 1
    · simp only [I,Finset.sum_filter,one_mul,g,X]
      congr 1
      funext t
      have ht : w t = signedExteriorWeight (F:=F) L A Z S attach false t :=
        (signed_exterior_weight_perm L A Z S attach false t).symm
      rw [ht]
      rfl
    · norm_num
      ring
  have hScale : Bp*((N:ℝ)^5*M) ≤ 2*D^4*W*L.sq := by
    calc
      _ = D^4*(Bp*((N:ℝ)^5*(q^3*τ^5*R^4+p*q^2*τ^5*R^4*L.I.h))) := by unfold M; ring
      _ ≤ D^4*(2*W*L.sq) := mul_le_mul_of_nonneg_left
        (signed_restoration_raw_scales L hOuter h.two).2 (by positivity)
      _ = _ := by ring
  have hΓ₁ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := h.two; omega))
    (by norm_num [eta])
  have hΓ₂ : scGam N ≤ scGam N^2 := by nlinarith
  have htail : Bp*((n:ℝ)*Λ^4*p) ≤ W*L.sq := by
    have hSq : 0 ≤ L.sq := Real.sqrt_nonneg _
    calc
      _ = ((n:ℝ)*Λ^4*scGam N*Bp)*L.sq := by unfold p T0; ring
      _ ≤ ((n:ℝ)*Λ^4*scGam N^2*Bp)*L.sq := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hBudget hSq
  change Bp*(∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖) ≤ _
  calc
    _ ≤ Bp*(2*Real.exp 1*((N:ℝ)^5*M)+50*((n:ℝ)*Λ^4*p)) := mul_le_mul_of_nonneg_left hR' hBp
    _ = (2*Real.exp 1)*(Bp*((N:ℝ)^5*M))+50*(Bp*((n:ℝ)*Λ^4*p)) := by ring
    _ ≤ (2*Real.exp 1)*((2*D^4*W*L.sq))+50*(W*L.sq) :=
      add_le_add (mul_le_mul_of_nonneg_left hScale (by positivity))
        (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ ≤ _ := by
      have hu := le_mul_of_one_le_left (mul_nonneg hW₀ (show 0 ≤ L.sq from Real.sqrt_nonneg _)) (one_le_pow₀ hℓ : 1 ≤ ℓ^12)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤50))).trans_eq
        (by unfold D; ring)

end ChaosF.S7
