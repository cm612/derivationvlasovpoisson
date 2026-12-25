module
public import ChaosF.Section7.Proofs.SignedFirstRepeatedRawBudget
public import ChaosF.Section7.Proofs.SignedRepeatSquareRates
public import ChaosF.Section7.Proofs.SignedFirstRepeatRoots
public import ChaosF.Section7.Proofs.SignedDiagonalWeights
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalConfidence
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalParameters

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1200000 in
/-- The two diagonal repeated-source costs at the quadratic scale; the
mixed term can be estimated on the unsquared first-row visit tree. -/
theorem signed_diagonal_repeat_good (T pad Cf cf K a A CΛ : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha₀ : 0 < a) (hA : 0 < A) (hCΛ : 0 ≤ CΛ)
    (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N) (hN : 16 ≤ N) (hCfN : Cf ≤ N)
      (hOuter : L.Outer) (hε : 0 < F.E.ε N)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (ha : L.I.a∈paddedWindow F.E.T pad) (hθ : F.θ ≤ F.E.T),
      let Bp := charge N/scRf N^2
      let W₀ := (N:ℝ)*scTau N^3*gg N
      let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-
        outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) u
      let X := fun x y => signedKernelImpulse F L B x y
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
          let R := fun (t : Fin 3 → Fin N) =>
            (∑ j ∈ (Finset.univ.image t).erase (t 0), min (T0 L) ‖X (Z (t 0)) (Z j)‖)
          ∀ rev : Bool, (T0 L)*Bp*(∑ t∈I, signedDiagonalWeight (F:=F) L A Z S rev t*R t) ≤
            C*logScale N^6*W₀*L.sq^2 := by
  let D := 2/Real.log 2+8*(2+2*Cf)
  have hD : 0 ≤ D := by unfold D; have hlog := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  obtain ⟨C,hC,hRep⟩ := signed_first_repeated_raw_budget T pad Cf cf A K D hCf hA hK hD
  obtain ⟨N₀,hCn⟩ := signed_repeated_confidence_at_smallest_mass a A CΛ ha₀ hCΛ mΛ
  refine ⟨C+72,by linarith,N₀,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ Λ hΛ hΛU hL hpad hτsmall hscale ha hθ
  dsimp only
  have hnPos : 1 ≤ N := by omega
  obtain ⟨hn,hAr,hBudget,hConf⟩ := hCn hN₀ hnPos L hOuter Λ hΛ hΛU
  obtain ⟨hδ,hWin,hSmall,hReverse,hδRat,hkb,hlR,hklog⟩ :=
    signed_repeated_physical_parameters L F hL hOuter hN Cf A pad hCf hCfN hA hAr hpad hτsmall ha hθ
  obtain ⟨hrr,_,_,hb,_,hb₀⟩ := signed_near_scale_bounds L hOuter hN
  obtain ⟨hR,hR₁,_⟩ := coarse_scale_bounds N h.two
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  obtain ⟨G,hG,hProb,hCost⟩ := hRep L χ hχ P Bs h hL hΛ hpad hA ha hWin hSmall hτsmall hscale
    hδ hReverse hε hh hrr (signedNearRadius N) hb _ hkb hR hR₁ _ hlR μ hμ hOuter hb₀ _ hn hklog hklog hδRat
  refine ⟨G,⟨hG,hProb.trans (by simpa only [one_mul] using hConf)⟩,?_⟩
  intro Z hZ S hS rev
  let W₀ := (N:ℝ)*scTau N^3*gg N
  let Bp := charge N/scRf N^2
  let p := T0 L
  let ℓ := logScale N
  let q := charge N
  let τ := scTau N
  let X := signedKernelImpulse F L (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-
      outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) u)
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let R := fun (t : Fin 3 → Fin N) (i : Fin 3) =>
      (∑ j ∈ (Finset.univ.image t).erase (t i), min p ‖X (Z (t i)) (Z j)‖)
  let t₀ := (⌈(a+4)*likelihoodScale N⌉₊:ℕ)
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hτ : 0 < τ := by unfold τ scTau powScale; positivity
  have hg : 0 < gg N := by unfold gg charge scTau scRf powScale; positivity
  have hq : 0 < q := by unfold q charge; positivity
  have hsq : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
  have hW₀ : 0 ≤ W₀ := by unfold W₀; positivity
  have hMargin := (signed_impulse_rate_margins L hOuter hnPos).2.2.2.2
  have hpow : (N:ℝ)^(-0.01:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hnPos) (by norm_num)
  have hMq : scGam N*q ≤ τ*gg N*L.sq :=
    ((div_le_iff₀ (by positivity : 0 < τ*gg N*L.sq)).mp (hMargin.trans hpow)).trans_eq (one_mul _)
  have hMd : p*((N:ℝ)*τ^2*q) ≤ W₀*L.sq^2 := by
    calc
      _ = ((N:ℝ)*τ^2*L.sq)*(scGam N*q) := by unfold p T0; ring
      _ ≤ ((N:ℝ)*τ^2*L.sq)*(τ*gg N*L.sq) := mul_le_mul_of_nonneg_left hMq (by positivity)
      _ = _ := by unfold W₀ τ; ring
  have hBd : p*((t₀:ℝ)*Λ^2*Bp*p) ≤ W₀*L.sq^2 := by
    calc
      _ = ((t₀:ℝ)*Λ^2*scGam N^2*Bp)*L.sq^2 := by unfold p T0; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hBudget.trans (signed_min_mass_le_diagonal N h.two)) (sq_nonneg _)
  have hCost₀ := hCost Z hZ S hS
  have hCost' : (p*Bp)*(∑ t∈I, signedFirstWeight (F:=F) L A Z S false t*(R t 0+R t 2)) ≤
      (C+72)*ℓ^6*W₀*L.sq^2 := by
    have hCost₁ : Bp*(∑ t∈I, signedFirstWeight (F:=F) L A Z S false t*(R t 0+R t 2)) ≤
        C*ℓ^6*((N:ℝ)*τ^2*q)+72*((t₀:ℝ)*Λ^2*Bp*p) := by
      simpa only [signed_first_weight_false,signedRetainedEdge] using hCost₀
    calc
      _ ≤ p*(C*ℓ^6*((N:ℝ)*τ^2*q)+72*((t₀:ℝ)*Λ^2*Bp*p)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCost₁ hp
      _ = C*ℓ^6*(p*((N:ℝ)*τ^2*q))+72*(p*((t₀:ℝ)*Λ^2*Bp*p)) := by ring
      _ ≤ C*ℓ^6*(W₀*L.sq^2)+72*(W₀*L.sq^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hMd (by positivity))
          (mul_le_mul_of_nonneg_left hBd (by norm_num))
      _ ≤ _ := by
        have hs := le_mul_of_one_le_left (mul_nonneg hW₀ (sq_nonneg L.sq)) (one_le_pow₀ hℓ : 1≤ℓ^6)
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤72))).trans_eq (by ring)
  have hw (t : Fin 3 → Fin N) : 0 ≤ signedFirstWeight (F:=F) L A Z S false t :=
    ((signed_diagonal_weight_le_first (F:=F) L A Z S false t).1).trans
      (signed_diagonal_weight_le_first (F:=F) L A Z S false t).2
  have hOrient := signed_first_repeat_roots (F:=F) L A Z S X hw (p*Bp)
    ((C+72)*ℓ^6*W₀*L.sq^2) (mul_nonneg hp hBp) hCost' rev
  change (p*Bp)*(∑ t∈I, signedDiagonalWeight (F:=F) L A Z S rev t*R t 0) ≤ _
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun t (_ : t∈I) =>
      mul_le_mul_of_nonneg_right (signed_diagonal_weight_le_first (F:=F) L A Z S rev t).2
        (Finset.sum_nonneg fun _ _ => le_min hp (norm_nonneg _))))
      (mul_nonneg hp hBp)).trans hOrient

end ChaosF.S7
