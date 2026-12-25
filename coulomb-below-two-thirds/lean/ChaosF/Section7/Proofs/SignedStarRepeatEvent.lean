module
public import ChaosF.Section7.Proofs.SignedMixedRetainedTreeEvents
public import ChaosF.Section7.Proofs.SignedMixedConditionalMoments
public import ChaosF.Section7.Proofs.SignedMixedCapsLog
public import ChaosF.Section7.Proofs.SignedStarRepeatedRate
public import ChaosF.Section7.Proofs.SignedNearImpulseSymmetry
public import ChaosF.Section7.Proofs.SignedRepeatedMomentReal

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1700000 in
/-- Repeated sources in the distinct-source star, simultaneously for all
pairs of distinct labels and every certified survivor list. -/
theorem signed_star_repeat_event (T pad Cf cf A K Dg : ℝ)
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
    let W := (N:ℝ)*scTau N^3*gg N
    (n:ℝ)*Λ^3*scGam N^2*Bp ≤ W →
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let X := fun x y => signedKernelImpulse F L B x y
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ ≤ 16*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
      let w := fun t : Fin 4 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) *
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)
      ∀ (r s : Fin 4), r≠s →
        T0 L*(Bp*(∑ t∈I, w t*min (T0 L) ‖X (Z (t r)) (Z (t s))‖)) ≤
          C₀*logScale N^9*W*L.sq^2 := by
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
  let W := (N:ℝ)*τ^3*gg N
  let p := T0 L
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let X := signedKernelImpulse F L B
  let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
  let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
  let Xe := fun x y => ENNReal.ofReal (min p ‖X x y‖)
  let D := U*ℓ^3
  let M := D^3*q^3*R^2*τ^4
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hBp : 0 ≤ Bp := by unfold Bp; positivity
  have hW₀ : 0 ≤ W := by unfold W gg charge scTau scRf powScale; positivity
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
  let ι := {rs : Fin 4 × Fin 4 // rs.1≠rs.2}
  let g := fun (rs : ι) (z : Fin 4 → Phase) => min p ‖X (z rs.1.1) (z rs.1.2)‖
  let parent : Fin 3 → Fin 4 := fun _ => 0
  let kind : Fin 3 → SignedEdgeKind := ![.visit,.suffix,.suffix]
  let swap : Fin 3 → Bool := fun _ => false
  let f := fun z : Fin 4 → Phase => signedSuffixVisitKernel F L A (z 0) (z 1) *
    signedSuffixH F L (z 0) (z 2)*signedSuffixH F L (z 0) (z 3)
  have hgm (rs : ι) : Measurable (g rs) := by
    apply measurable_const.min
    change Measurable ((fun z : Phase×Phase => ‖Function.uncurry X z‖) ∘
      fun z : Fin 4 → Phase => (z rs.1.1,z rs.1.2))
    exact hXm.norm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hgc (rs : ι) (z : Fin 4 → Phase) : 0 ≤ g rs z ∧ g rs z ≤ p :=
    ⟨le_min hp (norm_nonneg _),min_le_left _ _⟩
  have hPair (i : Fin 4) : Measurable (fun z : Fin 4 → Phase => (z 0,z i)) :=
    (measurable_pi_apply (0:Fin 4)).prodMk (measurable_pi_apply i)
  have hJ' : Measurable (fun z : Fin 4 → Phase => signedSuffixVisitKernel F L A (z 0) (z 1)) := by
    change Measurable (Function.uncurry (signedSuffixVisitKernel F L A) ∘ (fun z : Fin 4 → Phase => (z 0,z 1)))
    exact hJm.comp (hPair 1)
  have hH' (i : Fin 4) : Measurable (fun z : Fin 4 → Phase => signedSuffixH F L (z 0) (z i)) := by
    change Measurable (Function.uncurry (signedSuffixH F L) ∘ (fun z : Fin 4 → Phase => (z 0,z i)))
    exact hHm.comp (hPair i)
  have hfm : Measurable f := (hJ'.mul (hH' 2)).mul (hH' 3)
  have hfc (z : Fin 4 → Phase) : 0 ≤ f z ∧ f z ≤ 1 := by
    have hj₀ : 0 ≤ signedSuffixVisitKernel F L A (z 0) (z 1) ∧ signedSuffixVisitKernel F L A (z 0) (z 1) ≤ 1 := by
      unfold signedSuffixVisitKernel
      split_ifs <;> norm_num
    have hh (i : Fin 4) : 0 ≤ signedSuffixH F L (z 0) (z i) ∧ signedSuffixH F L (z 0) (z i) ≤ 1 :=
      ⟨signed_suffixH_nonneg _ _ _ _,min_le_left _ _⟩
    unfold f
    exact ⟨mul_nonneg (mul_nonneg hj₀.1 (hh 2).1) (hh 3).1,
      (mul_le_mul (mul_le_mul hj₀.2 (hh 2).2 (hh 2).1 zero_le_one) (hh 3).2 (hh 3).1 (by norm_num)).trans_eq (by norm_num)⟩
  have hMoment (rs : ι) : (∫ z, f z*g rs z ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ M := by
    have hL₂ := signed_star_mixed_moments μ J H Xe (ENNReal.measurable_ofReal.comp hJm)
      (ENNReal.measurable_ofReal.comp hHm) hXe hXeS _ _ _ _ hJ₁ hH₁ hJV hHU rs.1.1 rs.1.2 rs.2
    have hBound := hL₂.trans (signed_star_repeated_rate D q τ R hD hq hτ hR.le _ _ _ _ hj hs hv hu)
    have hEnn : (∫⁻ z, ENNReal.ofReal (f z*g rs z) ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ ENNReal.ofReal M := by
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans hBound
      change ENNReal.ofReal (f z*g rs z) = J (z 0) (z 1)*H (z 0) (z 2)*H (z 0) (z 3)*Xe (z rs.1.1) (z rs.1.2)
      rw [ENNReal.ofReal_mul (hfc z).1]
      unfold f
      rw [ENNReal.ofReal_mul (mul_nonneg (by unfold signedSuffixVisitKernel; split_ifs <;> norm_num)
        (signed_suffixH_nonneg _ _ _ _)),
        ENNReal.ofReal_mul (by unfold signedSuffixVisitKernel; split_ifs <;> norm_num)]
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
  have hk2 : kind 2=.suffix := rfl
  have hMoment' (rs : ι) : (∫ z, (∏ j : Fin 3, signedMixedEdge F L A Cf (kind j) (z (parent j)) (z j.succ))*
      g rs z ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ M := by
    simpa only [Fin.prod_univ_three,parent,hk0,hk1,hk2,he0,he1,he2,signedMixedEdge,signedEdgeKernel,f] using hMoment rs
  obtain ⟨G,hG,hGP,hGB⟩ := signed_mixed_retained_tree_events L P Bs T pad Cf cf A Λ h hL hpad hA.le hΛ
    ha hWc μ n hn parent (fun _ => by unfold parent; simp) kind swap g hgm p M hp hM hgc hMoment'
  have hCard : Fintype.card ι ≤ 16 := by
    have hcard := Fintype.card_le_of_injective (f:= (Subtype.val : ι → Fin 4 × Fin 4)) Subtype.val_injective
    simpa only [Fintype.card_prod,Fintype.card_fin] using hcard
  refine ⟨G,hG,hGP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) bot_le),?_⟩
  intro Z hZ S hS r s hrs
  let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let w := fun t : Fin 4 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
    signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
    signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)
  have hRaw := hGB Z hZ S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) ⟨(r,s),hrs⟩
  have hR' : (∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖) ≤
      2*Real.exp 1*((N:ℝ)^4*M)+32*((n:ℝ)*Λ^3*p) := by
    convert hRaw using 1
    · simp only [I,Finset.sum_filter,Fin.prod_univ_three,one_mul,w,parent,hk0,hk1,hk2,he0,he1,he2,swap,g,X,
        Bool.false_eq_true,if_false,Function.comp_apply,signedRetainedEdge]
    · norm_num
      ring
  have hScale : p*(Bp*((N:ℝ)^4*M)) ≤ D^3*W*L.sq^2 :=
    signed_star_repeated_square_scale L hOuter h.two D hD
  have htail : p*(Bp*((n:ℝ)*Λ^3*p)) ≤ W*L.sq^2 := by
    calc
      _ = ((n:ℝ)*Λ^3*scGam N^2*Bp)*L.sq^2 := by unfold p T0; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)
  change p*(Bp*(∑ t∈I, w t*min p ‖X (Z (t r)) (Z (t s))‖)) ≤ _
  calc
    _ ≤ p*(Bp*(2*Real.exp 1*((N:ℝ)^4*M)+32*((n:ℝ)*Λ^3*p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' hBp) hp
    _ = (2*Real.exp 1)*(p*(Bp*((N:ℝ)^4*M)))+32*(p*(Bp*((n:ℝ)*Λ^3*p))) := by ring
    _ ≤ (2*Real.exp 1)*(D^3*W*L.sq^2)+32*(W*L.sq^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hScale (by positivity))
        (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ ≤ _ := by
      have hu := le_mul_of_one_le_left (mul_nonneg hW₀ (sq_nonneg L.sq)) (one_le_pow₀ hℓ : 1 ≤ ℓ^9)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤32))).trans_eq
        (by unfold D; ring)

end ChaosF.S7
