module
public import ChaosF.Section7.Proofs.SignedExteriorRepeatEvent
public import ChaosF.Section7.Proofs.SignedExteriorRoots
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalConfidence
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalParameters

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1300000 in
/-- The repeated-source part of either rooted exterior price,
off one event at the target likelihood confidence. -/
theorem signed_exterior_repeat_good (T pad Cf cf K a A CΛ : ℝ)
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
      (ha : L.I.a∈paddedWindow F.E.T pad) (hθ : F.θ ≤ F.E.T)
      (hEnd : L.T'=F.θ) (attach : Bool),
      let Bp := charge N/scRf N^2
      let W₀ := (N:ℝ)*scTau N^5*ff N
      let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-
        outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) u
      let X := fun x y => signedKernelImpulse F L B x y
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
          let R := fun (i : Fin N) (T : Finset (Fin N)) =>
            (∑ j ∈ T.erase i, min (T0 L) ‖X (Z i) (Z j)‖)
          ∀ v : Bool, Bp*(∑ t∈I, signedExteriorWeight (F:=F) L A Z S attach v t*R (t 0) (Finset.univ.image t)) ≤
            C*logScale N^12*W₀*L.sq := by
  let D := 2/Real.log 2+8*(2+2*Cf)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨C,hC,hRep⟩ := signed_exterior_repeat_event T pad Cf cf A K D hCf hA hK hD
  obtain ⟨N₀,hCn⟩ := signed_repeated_confidence_at_smallest_mass (a+4) A (1+CΛ^4)
    (by linarith) (by positivity) (mΛ*4)
  refine ⟨4*C,by positivity,N₀,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ Λ hΛ hΛU hL hpad hτsmall hscale ha hθ hEnd attach
  dsimp only
  have hnPos : 1 ≤ N := by omega
  have hℓ : 1 ≤ logScale N := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hΛ₃ : 0 ≤ Λ^4 := pow_nonneg hΛ 4
  have hΛ' : 1+Λ^4 ≤ (1+CΛ^4)*logScale N^(mΛ*4) := by
    have hh := pow_le_pow_left₀ hΛ hΛU 4
    rw [mul_pow,←pow_mul] at hh
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hℓ) hh
  obtain ⟨hn,hAr,hBudget,hConf⟩ := hCn hN₀ hnPos L hOuter (1+Λ^4) (by linarith) hΛ'
  let n := ⌈((a+4)+4)*likelihoodScale N⌉₊
  let Bp := charge N/scRf N^2
  let W₀ := (N:ℝ)*scTau N^5*ff N
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hBudget' : (n:ℝ)*Λ^4*scGam N^2*Bp ≤ W₀ := by
    have hq : Λ^4 ≤ (1+Λ^4)^2 := by nlinarith [sq_nonneg (Λ^4)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)) (sq_nonneg _)) hBp).trans
      hBudget
  obtain ⟨hδ,hWin,hSmall,hReverse,hδRat,hkb,hlR,hklog⟩ :=
    signed_repeated_physical_parameters L F hL hOuter hN Cf A pad hCf hCfN hA hAr hpad hτsmall ha hθ
  obtain ⟨hrr,_,_,hb,_,hb₀⟩ := signed_near_scale_bounds L hOuter hN
  obtain ⟨hR,hR₁,_⟩ := coarse_scale_bounds N h.two
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hFull : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [h.ok.start, ht.1, h.env.data.pad_pos], by linarith [ht.2,hθ,h.env.data.pad_pos]⟩
  have hdur := sub_nonneg.mpr h.ok.order
  have hFullSmall : Cf*(F.θ-F.α)^2 ≤ 1/4 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdur h.ok.length 2) hCf).trans
      (hτsmall.trans (by norm_num))
  obtain ⟨G,hG,hProb,hCost⟩ := hRep L χ hχ P Bs h hL hΛ hpad hA ha hWin hSmall hτsmall hscale
    hδ hReverse hε hh hrr (signedNearRadius N) hb _ hkb hR hR₁ _ hlR μ hμ hOuter hEnd hFull hFullSmall attach hb₀ n hn hklog hklog hδRat hBudget'
  refine ⟨G,⟨hG,hProb.trans ?_⟩,?_⟩
  · let p := likelihoodScale N
    have hp₁ : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast hnPos) (by norm_num [eta])
    have hp₂ : 3 ≤ Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]
    have hc : 7 ≤ Real.exp (4*p) := by
      rw [show 4*p=2*p+2*p by ring,Real.exp_add]
      exact (show (7:ℝ) ≤ 3*3 by norm_num).trans
        (mul_le_mul hp₂ hp₂ (by norm_num) (Real.exp_nonneg _))
    have ht : (7:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(a+4)*p)) ≤ ENNReal.ofReal (Real.exp (-a*p)) := by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤7)]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans_eq
        (by rw [←Real.exp_add]; congr 1; ring)
    change (25:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ))) ≤ _
    rw [one_mul]
    calc
      _ ≤ (7*4:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num) bot_le
      _ = 7*(4*ENNReal.ofReal (Real.exp (-(n:ℝ)))) := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hConf bot_le).trans ht
  intro Z hZG S hS v
  let p := T0 L
  let U := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-
    outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) x
  let X := signedKernelImpulse F L U
  let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
  let R := fun (i : Fin N) (T : Finset (Fin N)) => (∑ j∈T.erase i, min p ‖X (Z i) (Z j)‖)
  let w := signedExteriorWeight (F:=F) L A Z S attach
  let w₀ := signedExteriorBase (F:=F) L A Z S attach
  let c := C*logScale N^12*W₀*L.sq
  let r := signedExteriorRoot v
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hr : r=0 ∨ r=4 := by cases v <;> decide
  have hOne (s : Fin 5) (hs : r≠s) : Bp*(∑ t∈I, w₀ t*min p ‖X (Z (t r)) (Z (t s))‖) ≤ c := by
    exact hCost Z hZG S hS r s hr hs
  have hRe := signed_exterior_reindex (F:=F) L A Z S attach v R
  change (∑ t∈I,w₀ t*R (t r) (Finset.univ.image t)) =
    ∑ t∈I,w v t*R (t 0) (Finset.univ.image t) at hRe
  have hEq (t : Fin 5→Fin N) (ht : t∈I) :
      R (t r) (Finset.univ.image t) = ∑ s∈Finset.univ.erase r,min p ‖X (Z (t r)) (Z (t s))‖ := by
    have hIn := (Finset.mem_filter.mp ht).2
    unfold R
    rw [←Finset.image_erase hIn,Finset.sum_image hIn.injOn]
  change Bp*(∑ t∈I,w v t*R (t 0) (Finset.univ.image t)) ≤ _
  rw [←hRe]
  have hRe' : (∑ t∈I,w₀ t*R (t r) (Finset.univ.image t)) =
      ∑ s∈Finset.univ.erase r,∑ t∈I,w₀ t*min p ‖X (Z (t r)) (Z (t s))‖ := by
    calc
      _ = ∑ t∈I, ∑ s∈Finset.univ.erase r,w₀ t*min p ‖X (Z (t r)) (Z (t s))‖ := by
        exact Finset.sum_congr rfl (fun t ht => by rw [hEq t ht,Finset.mul_sum])
      _ = _ := Finset.sum_comm
  rw [hRe',Finset.mul_sum]
  refine (Finset.sum_le_sum (fun s hs => hOne s (Finset.ne_of_mem_erase hs).symm)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ r),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  unfold c
  ring

end ChaosF.S7
