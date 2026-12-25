module
public import ChaosF.Section7.Proofs.SignedMixedRetainedTreeEvents
public import ChaosF.Section7.Proofs.SignedMixedConditionalMoments
public import ChaosF.Section7.Proofs.SignedMixedCapsLog
public import ChaosF.Section7.Proofs.SignedCrossMixedMoments
public import ChaosF.Section7.Proofs.SignedRestorationMixedRates
public import ChaosF.Section7.Proofs.SignedNearImpulseSymmetry
public import ChaosF.Section7.Proofs.SignedRepeatedMomentReal

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1700000 in
/-- The repeated costs of the first restoration price for either cross
receiver, with the original directed suffix between the two visits. -/
theorem signed_cross_repeat_event (T pad Cf cf A K Dg : ℝ)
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
    (hOuter : L.Outer) (hb₀ : b ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hk' : (k:ℝ)+1 ≤ Dg*logScale N) (hl' : (l:ℝ)+1 ≤ Dg*logScale N)
    (hδ' : A*scRf N/δ ≤ Dg*logScale N^2),
    let Bp := charge N/scRf N^2
    let W := (N:ℝ)*scTau N^3*ff N
    (n:ℝ)*Λ^3*scGam N^2*Bp ≤ W →
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let X := fun x y => signedKernelImpulse F L B x y
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ ≤ 16*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
      let w := fun t : Fin 4 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) *
        signedVisitRow (F:=F) L A Z S (t 2) (t 3)
      ∀ (r s : Fin 4), (r=0 ∨ r=2) → r≠s →
        Bp*(∑ t∈I, w t*min (T0 L) ‖X (Z (t r)) (Z (t s))‖) ≤
          C₀*logScale N^9*W*L.sq := by
  obtain ⟨U,hU,hCaps⟩ := signed_mixed_caps_log A K Cf cf Dg hA₀ hK hCf hDg
  refine ⟨2*Real.exp 1*U^3+32,by positivity,?_⟩
  intro F N L χ hχ P Bs h Λ δ hL hΛ hpad hA ha hW hsmall hτsmall hscale
    hδ hδR he hh hd b hb k hk hR hR₁ l hl μ hprob hμ hOuter hb₀ n hn hk' hl' hδ'
  dsimp only
  intro hBudget
  let q := charge N
  let τ := scTau N
  let R := scRf N
  let ℓ := logScale N
  let Bp := q/R^2
  let W := (N:ℝ)*τ^3*ff N
  let p := T0 L
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let X := signedKernelImpulse F L B
  let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
  let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
  let Xe := fun x y => ENNReal.ofReal (min p ‖X x y‖)
  let D := U*ℓ^3
  let M := D^3*q^2*τ^3*R^4
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hBp : 0 ≤ Bp := by unfold Bp; positivity
  have hW₀ : 0 ≤ W := by unfold W ff scTau scRf powScale; positivity
  have hM : 0 ≤ M := by unfold M; positivity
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
  let ι := {rs : Fin 4 × Fin 4 // (rs.1=0 ∨ rs.1=2) ∧ rs.1≠rs.2}
  let g := fun (rs : ι) (z : Fin 4 → Phase) => min p ‖X (z rs.1.1) (z rs.1.2)‖
  let parent : Fin 3 → Fin 4 := ![0,0,2]
  let kind : Fin 3 → SignedEdgeKind := ![.visit,.suffix,.visit]
  let swap : Fin 3 → Bool := fun _ => false
  let f := fun z : Fin 4 → Phase => signedSuffixVisitKernel F L A (z 0) (z 1) *
    signedSuffixH F L (z 0) (z 2)*signedSuffixVisitKernel F L A (z 2) (z 3)
  have hgm (rs : ι) : Measurable (g rs) := by
    apply measurable_const.min
    change Measurable ((fun z : Phase×Phase => ‖Function.uncurry X z‖) ∘
      fun z : Fin 4 → Phase => (z rs.1.1,z rs.1.2))
    exact hXm.norm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hgc (rs : ι) (z : Fin 4 → Phase) : 0 ≤ g rs z ∧ g rs z ≤ p :=
    ⟨le_min hp (norm_nonneg _),min_le_left _ _⟩
  have hPair (i j : Fin 4) : Measurable (fun z : Fin 4 → Phase => (z i,z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hJ' (i j : Fin 4) : Measurable (fun z : Fin 4 → Phase => signedSuffixVisitKernel F L A (z i) (z j)) := by
    change Measurable (Function.uncurry (signedSuffixVisitKernel F L A) ∘ (fun z : Fin 4 → Phase => (z i,z j)))
    exact hJm.comp (hPair i j)
  have hH' : Measurable (fun z : Fin 4 → Phase => signedSuffixH F L (z 0) (z 2)) := by
    change Measurable (Function.uncurry (signedSuffixH F L) ∘ (fun z : Fin 4 → Phase => (z 0,z 2)))
    exact hHm.comp (hPair 0 2)
  have hfm : Measurable f := ((hJ' 0 1).mul hH').mul (hJ' 2 3)
  have hfc (z : Fin 4 → Phase) : 0 ≤ f z ∧ f z ≤ 1 := by
    have hj₀ (i j : Fin 4) : 0 ≤ signedSuffixVisitKernel F L A (z i) (z j) ∧ signedSuffixVisitKernel F L A (z i) (z j) ≤ 1 := by
      unfold signedSuffixVisitKernel
      split_ifs <;> norm_num
    have hh (i : Fin 4) : 0 ≤ signedSuffixH F L (z 0) (z i) ∧ signedSuffixH F L (z 0) (z i) ≤ 1 :=
      ⟨signed_suffixH_nonneg _ _ _ _,min_le_left _ _⟩
    unfold f
    exact ⟨mul_nonneg (mul_nonneg (hj₀ 0 1).1 (hh 2).1) (hj₀ 2 3).1,
      (mul_le_mul (mul_le_mul (hj₀ 0 1).2 (hh 2).2 (hh 2).1 zero_le_one) (hj₀ 2 3).2 (hj₀ 2 3).1 (by norm_num)).trans_eq (by norm_num)⟩
  have hMoment (rs : ι) : (∫ z, f z*g rs z ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ M := by
    have hL₂ := signed_cross_mixed_moments μ J H Xe (ENNReal.measurable_ofReal.comp hJm)
      (ENNReal.measurable_ofReal.comp hHm) hXe (fun x y => congrArg ENNReal.ofReal (signed_suffixH_symm F L x y)) _ _ _ _ hJ₁ hH₁ hJV hHU rs.1.1 rs.1.2 rs.2.1 rs.2.2
    have hBound := hL₂.trans (signed_restoration_edge_products D q τ R p L.I.h hD hq hτ hR.le hp hh.le _ _ _ _ 0 hj hs hv hu bot_le).1
    have hEnn : (∫⁻ z, ENNReal.ofReal (f z*g rs z) ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ ENNReal.ofReal M := by
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans hBound
      change ENNReal.ofReal (f z*g rs z) = J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 2)*Xe (z rs.1.1) (z rs.1.2)
      rw [ENNReal.ofReal_mul (hfc z).1]
      unfold f
      rw [ENNReal.ofReal_mul (mul_nonneg (by unfold signedSuffixVisitKernel; split_ifs <;> norm_num)
        (signed_suffixH_nonneg _ _ _ _)),
        ENNReal.ofReal_mul (by unfold signedSuffixVisitKernel; split_ifs <;> norm_num)]
      unfold J H Xe g
      ac_rfl
    have ht := signed_repeated_moment_real (Measure.pi fun _ : Fin 4 => μ) (fun z => f z*g rs z)
      (hfm.mul (hgm rs)) p hp
      (fun z => ⟨mul_nonneg (hfc z).1 (hgc rs z).1,
        (mul_le_of_le_one_left (hgc rs z).1 (hfc z).2).trans (hgc rs z).2⟩)
      (ENNReal.ofReal M) ENNReal.ofReal_ne_top hEnn
    simpa only [ENNReal.toReal_ofReal hM] using ht
  have he0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have he1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have he2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hk0 : kind 0=.visit := rfl
  have hk1 : kind 1=.suffix := rfl
  have hk2 : kind 2=.visit := rfl
  have hp0 : parent 0=0 := rfl
  have hp1 : parent 1=0 := rfl
  have hp2 : parent 2=2 := rfl
  have hMoment' (rs : ι) : (∫ z, (∏ j : Fin 3, signedMixedEdge F L A Cf (kind j) (z (parent j)) (z j.succ))*
      g rs z ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ M := by
    simpa only [Fin.prod_univ_three,hp0,hp1,hp2,hk0,hk1,hk2,he0,he1,he2,signedMixedEdge,signedEdgeKernel,f] using hMoment rs
  obtain ⟨G,hG,hGP,hGB⟩ := signed_mixed_retained_tree_events L P Bs T pad Cf cf A Λ h hL hpad hA.le hΛ
    ha hWc μ n hn parent (fun i => by fin_cases i <;> decide) kind swap g hgm p M hp hM hgc hMoment'
  have hCard : Fintype.card ι ≤ 16 := by
    have hcard := Fintype.card_le_of_injective (f:= (Subtype.val : ι → Fin 4 × Fin 4)) Subtype.val_injective
    simpa only [Fintype.card_prod,Fintype.card_fin] using hcard
  refine ⟨G,hG,hGP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) bot_le),?_⟩
  intro Z hZ S hS r s hr hrs
  let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let w := fun t : Fin 4 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
    signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
    signedVisitRow (F:=F) L A Z S (t 2) (t 3)
  have hRaw := hGB Z hZ S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) ⟨(r,s),hr,hrs⟩
  have hR' : (∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖) ≤
      2*Real.exp 1*((N:ℝ)^4*M)+32*((n:ℝ)*Λ^3*p) := by
    convert hRaw using 1
    · simp only [I,Finset.sum_filter,Fin.prod_univ_three,one_mul,w,parent,hk0,hk1,hk2,he0,he1,he2,swap,g,X,
        Bool.false_eq_true,if_false,Function.comp_apply,signedRetainedEdge]
      congr 1
    · norm_num
      ring
  have hScale : Bp*((N:ℝ)^4*M) ≤ D^3*W*L.sq := by
    calc
      _ = D^3*(Bp*((N:ℝ)^4*(q^2*τ^3*R^4))) := by unfold M; ring
      _ ≤ D^3*(W*L.sq) := mul_le_mul_of_nonneg_left
        (signed_restoration_raw_scales L hOuter h.two).1 (by positivity)
      _ = _ := by ring
  have hΓ₁ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := h.two; omega))
    (by norm_num [eta])
  have hΓ₂ : scGam N ≤ scGam N^2 := by nlinarith
  have htail : Bp*((n:ℝ)*Λ^3*p) ≤ W*L.sq := by
    have hSq : 0 ≤ L.sq := Real.sqrt_nonneg _
    calc
      _ = ((n:ℝ)*Λ^3*scGam N*Bp)*L.sq := by unfold p T0; ring
      _ ≤ ((n:ℝ)*Λ^3*scGam N^2*Bp)*L.sq := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hBudget hSq
  change Bp*(∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖) ≤ _
  calc
    _ ≤ Bp*(2*Real.exp 1*((N:ℝ)^4*M)+32*((n:ℝ)*Λ^3*p)) := mul_le_mul_of_nonneg_left hR' hBp
    _ = (2*Real.exp 1)*(Bp*((N:ℝ)^4*M))+32*(Bp*((n:ℝ)*Λ^3*p)) := by ring
    _ ≤ (2*Real.exp 1)*(D^3*W*L.sq)+32*(W*L.sq) :=
      add_le_add (mul_le_mul_of_nonneg_left hScale (by positivity))
        (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ ≤ _ := by
      have hu := le_mul_of_one_le_left (mul_nonneg hW₀ (show 0 ≤ L.sq from Real.sqrt_nonneg _)) (one_le_pow₀ hℓ : 1 ≤ ℓ^9)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤32))).trans_eq
        (by unfold D; ring)

end ChaosF.S7
