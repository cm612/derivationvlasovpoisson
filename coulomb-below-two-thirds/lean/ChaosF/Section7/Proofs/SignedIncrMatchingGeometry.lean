module

public import ChaosF.Section7.Proofs.SignedIncrActualSuffixJets
public import ChaosF.Section7.Proofs.SignedIncrGateRaw
public import ChaosF.Section7.Proofs.SignedIncrProbeBridge
public import ChaosF.Section7.Proofs.SignedIncrOffsets
public import ChaosF.Section7.Proofs.SignedIncrDprime

@[expose] public section
namespace ChaosF.S7
open Set Metric S6 ChaosF.Proofs
open scoped NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- One positive gate witness supplies the two raw geometries uniformly
over all the subsequent conditional freezings. -/
theorem signed_incr_matching_geometry (Bs : ℕ → ℝ) (Cf pad : ℝ) (hCf : 0 ≤ Cf) (hpad : 0<pad) :
    ∃ K K₀ : ℝ, 0<K ∧ 0<K₀ ∧ ∀ {F : Pred} {N n : ℕ}
      (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N) (P : Prof) (T cf : ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
      (A Λ : ℝ) (hΛ : 0 ≤ Λ) {ΛL : ℝ} (hL : L.Ok F ΛL) (ho : L.Outer)
      (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (C₁ : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n)
      (hi : (M e).1∈S) (hj : (M e).2∈S)
      (y : Pos) (t : ℝ) (ht : t∈Icc L.I.b L.T')
      (hR : 0<scRf N) (hτ : 0<scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hRτ : scRf N ≤ scTau N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hsmall : 2*K₀*scTau N*T0 L ≤ scRf N) (hΓ : 250/gz 2 N ≤ 1)
      (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
      (hVU : scYv N ≤ scUv N)
      (Lφ : ℝ≥0) (hLip : LipschitzWith Lφ F.P.φ)
      (hGate : let B := max 0 (Bs 0); let C := 500*max 0 (Bs 1)+168*(Lφ:ℝ)*B
        gz 1 N*(2*gz (-3) N+(15625000+2000*B+250000*C)*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1)
      (H J : ℝ) (hH : 0 ≤ H) (hJ : 2 ≤ J)
      (hJ' : ∀ k : ℕ, 2 ≤ k → k ≤ 9 → frozenJetConst Bs k ≤ J)
      (hX : ∀ u∈Icc L.I.a F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u) ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u) x‖ ≤ H*scRf N^2)
      (hE : ∀ u∈Icc L.I.a F.θ,
        ContDiff ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u x)) ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u x)) x‖ ≤ H*scRf N^2)
      (hη : frozenErrorConst Bs H*scRf N ≤ 1/16)
      (hrow : ∀ B : ℝ, B ≤ 125000/gz 2 N*Λ →
        B ≤ 1 ∧ 2*scTau N+(frozenJetConst Bs 1*B+2*Cf*scTau N^2) ≤ 1/16)
      (hD : K*dpair F L χ Zh M e ≤ scRf N/8),
      let s := L.I.a
      let i := (M e).1
      let j := (M e).2
      let R := scRf N
      let Z (x : Pos) := shift Zh (freeze M C₁ e (glue M ξ (Function.update ω e (x,y))))
      let Z₀ (x : Pos) := frozenRawArray Zh M ξ C₁ ω e x
      let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
      let Q (x : Pos) := Qhat F L χ Zh (signedIncrRawLeft Zh M ξ C₁ ω e x y) i j t
      (∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j=0) ∨
      ((∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j≠0 → F.den s (Z x) i j=1) ∧
       (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Y₀) x) ∧
       (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
       (∀ x∈ball (0:Pos) 3, ‖Q x‖ ≤ K*dpair F L χ Zh M e ∧
         DifferentiableAt ℝ Q x ∧ ‖fderiv ℝ Q x‖ ≤ R/8) ∧ ‖Q 0‖ ≤ R/8) := by
  obtain ⟨K,K₀,hK,hK₀,hQ⟩ := signed_incr_actual_suffix_jets Cf pad hCf hpad Bs
  refine ⟨K,K₀,hK,hK₀,?_⟩
  intro F N n L χ Zh P T cf h hP A Λ hΛ ΛL hL ho S hS M hM ξ C₁ ω e hi hj y t ht
    hR hτ hτs hRτ hexp hsmall hΓ hf hy hu hVU Lφ hLip hGate H J hH hJ hJ' hX hE hη hrow hD
  dsimp only
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let η (x : Pos) := freeze M C₁ e (glue M ξ (Function.update ω e (x,y)))
  have hη₀ (x : Pos) : ∀ k, ‖η x k‖ ≤ 1 :=
    signed_incr_frozen_unit M ξ C₁ (Function.update ω e (x,y)) e
  by_cases heg : ∀ x, ‖x‖ ≤ 1 → F.mult s (shift Zh (η x)) i j=0
  · exact Or.inl heg
  push_neg at heg
  obtain ⟨x₀,hx₀,hf₀⟩ := heg
  have hmp (x : Pos) (hm : F.mult s (shift Zh (η x)) i j≠0) :
      0<F.mult s (shift Zh (η x)) i j :=
    lt_of_le_of_ne (cap_mult_unit s (shift Zh (η x)) hP i j).1 hm.symm
  have hpos := hmp x₀ hf₀
  have ht' : t∈Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  obtain ⟨W,hDmap,_,hImap,_⟩ := signed_incr_actual_map_of_gate s t Zh M ξ C₁ ω e
    P Bs T pad Cf cf h ht' hR hτ.le (hτs.trans (min_le_left _ _)) hexp H J hH hJ hJ' hX hE hη
    hP A Λ S hS hi (η x₀) (hη₀ x₀) hpos hτ hf hy hu hrow
  obtain ⟨hq,hqj⟩ := hQ L χ P T cf h hP hL ho hτ hτs hR hRτ hexp hsmall hΓ
    Zh (η 0) (η x₀) (hη₀ 0) (hη₀ x₀) i i j hpos t ht
  have hRaw : signedIncrRawProbe Zh (η 0) i =
      fun x => signedIncrRawLeft Zh M ξ C₁ ω e x y :=
    funext (fun x => (signed_incr_raw_left_probe Zh M ξ C₁ ω e x y).symm)
  rw [hRaw] at hq hqj
  have hbounds (x : Pos) (hx : x∈ball (0:Pos) 3) :
      ‖Qhat F L χ Zh (signedIncrRawLeft Zh M ξ C₁ ω e x y) i j t‖ ≤ K*dpair F L χ Zh M e :=
    by simpa only [norm_iteratedFDeriv_zero,dpair,i,j] using hqj x hx 0 (by norm_num)
  refine Or.inr ⟨?_,hDmap,hImap,?_,(hbounds 0 (mem_ball_self (by norm_num))).trans hD⟩
  · intro x hx hm
    exact (signed_incr_gate_both_raw s Zh (η x) P Bs T pad Cf cf A Λ h hP hLip S hS i j hi hj hΛ
      hexp (hη₀ x) hR hτ hf hy hu hVU (hmp x hm) hGate).1
  · intro x hx
    refine ⟨hbounds x hx,(hq.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_ball.mem_nhds hx),?_⟩
    have hh := hqj x hx 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hh
    exact hh.trans (by simpa only [dpair,i,j] using hD)

end ChaosF.S7
