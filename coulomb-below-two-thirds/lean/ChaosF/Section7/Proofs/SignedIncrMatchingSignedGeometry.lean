module

public import ChaosF.Section7.Proofs.SignedIncrActualSuffixJets
public import ChaosF.Section7.Proofs.SignedIncrGateAllRaw
public import ChaosF.Section7.Proofs.SignedIncrReferenceJets
public import ChaosF.Section7.Proofs.SignedIncrProbeBridge
public import ChaosF.Section7.Proofs.SignedIncrOffsets
public import ChaosF.Section7.Proofs.SignedIncrDprime

@[expose] public section
namespace ChaosF.S7
open Set Metric S6 ChaosF.Proofs
open scoped NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- A positive multiplier on any unit array gives all the signed
chart data for every coordinate probe and its fixed partner. -/
theorem signed_incr_matching_signed_geometry (Bs : ℕ → ℝ) (Cf pad : ℝ) (hCf : 0 ≤ Cf) (hpad : 0<pad) :
    ∃ K K₀ : ℝ, 0<K ∧ 0<K₀ ∧ ∀ {F : Pred} {N n : ℕ}
      (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N) (P : Prof) (T cf : ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
      (A Λ : ℝ) (hΛ : 0 ≤ Λ) {ΛL : ℝ} (hL : L.Ok F ΛL) (ho : L.Outer)
      (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (C₁ : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n)
      (hi : (M e).1 ∈ S) (hj : (M e).2 ∈ S)
      (ζ : Fin N → Pos) (hζ : ∀ k,‖ζ k‖ ≤ 1)
      (hgate : 0<F.mult L.I.a (shift Zh ζ) (M e).1 (M e).2)
      (y : Pos) (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
      (hR : 0<scRf N) (hτ : 0<scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hRτ : scRf N ≤ scTau N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hsmall : 2*K₀*scTau N*T0 L ≤ scRf N) (hΓ : 250/gz 2 N ≤ 1)
      (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
      (hVU : scYv N ≤ scUv N)
      (Lφ : ℝ≥0) (hLip : LipschitzWith Lφ F.P.φ)
      (hGate : let B := max 0 (Bs 0); let C := 500*max 0 (Bs 1)+168*(Lφ:ℝ)*B
        let E := 162000+8400*(Lφ:ℝ)
        gz 1 N*(2*gz (-3) N+(15625000+2*B*(1000+125000*E)+250000*C)*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1)
      (H J : ℝ) (hH : 0 ≤ H) (hJ : 2 ≤ J)
      (hJ' : ∀ k : ℕ, 2 ≤ k → k ≤ 9 → frozenJetConst Bs k ≤ J)
      (hX : ∀ u ∈ Icc L.I.a F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u) ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) L.I.a (Zh (M e).1) u) x‖ ≤ H*scRf N^2)
      (hE : ∀ u ∈ Icc L.I.a F.θ,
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
      (∀ x,‖x‖ ≤ 1 → F.den s (Z x) i j=1) ∧
      (∀ x ∈ ball (0:Pos) 3,DifferentiableAt ℝ (frozenNormalize R Y₀) x) ∧
      (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
      ContDiffOn ℝ 2 Q (ball (0:Pos) 3) ∧
      (∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k Q x‖ ≤ K*dpair F L χ Zh M e) ∧
      ∃ ψ : Pos → Pos, ψ 0=0 ∧ ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) ∧
        (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
        (∀ x ∈ ball (0:Pos) 3,∀ k : ℕ,1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k ψ x‖ ≤ J) ∧
        (∀ x ∈ ball (0:Pos) 3,dist (frozenNormalize R Y₀ x) (ψ x) ≤ frozenErrorConst Bs H*R) ∧
        (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y₀) x-fderiv ℝ ψ x‖ ≤ frozenErrorConst Bs H*R) := by
  obtain ⟨K,K₀,hK,hK₀,hQ⟩ := signed_incr_actual_suffix_jets Cf pad hCf hpad Bs
  refine ⟨K,K₀,hK,hK₀,?_⟩
  intro F N n L χ Zh P T cf h hP A Λ hΛ ΛL hL ho S hS M hM ξ C₁ ω e hi hj ζ hζ hgate y t ht
    hR hτ hτs hRτ hexp hsmall hΓ hf hy hu hVU Lφ hLip hGate H J hH hJ hJ' hX hE hη hrow hD
  dsimp only
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let η (x : Pos) := freeze M C₁ e (glue M ξ (Function.update ω e (x,y)))
  have hη₀ (x : Pos) : ∀ k, ‖η x k‖ ≤ 1 :=
    signed_incr_frozen_unit M ξ C₁ (Function.update ω e (x,y)) e
  have ht' : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  obtain ⟨W,hDmap,hW,hImap,hWn,hval,hder,hWj⟩ := signed_incr_actual_map_of_gate s t Zh M ξ C₁ ω e
    P Bs T pad Cf cf h ht' hR hτ.le (hτs.trans (min_le_left _ _)) hexp H J hH hJ hJ' hX hE hη
    hP A Λ S hS hi ζ hζ hgate hτ hf hy hu hrow
  obtain ⟨hq,hqj⟩ := hQ L χ P T cf h hP hL ho hτ hτs hR hRτ hexp hsmall hΓ
    Zh (η 0) ζ (hη₀ 0) hζ i i j hgate t ht
  have hRaw : signedIncrRawProbe Zh (η 0) i =
      fun x => signedIncrRawLeft Zh M ξ C₁ ω e x y :=
    funext (fun x => (signed_incr_raw_left_probe Zh M ξ C₁ ω e x y).symm)
  rw [hRaw] at hq hqj
  refine ⟨?_,hDmap,hImap,hq,?_,frozenNormalize (scRf N) W,?_,hW,hWn,?_,hval,hder⟩
  · intro x hx
    exact (signed_incr_gate_all_raw s Zh (η x) ζ P Bs T pad Cf cf A Λ h hP hLip S hS i j hi hΛ
      hexp (hη₀ x) hζ hR hτ hf hy hu hVU hgate hGate).1
  · exact fun x hx k hk => by simpa only [dpair,i,j] using hqj x hx k hk
  · unfold frozenNormalize
    simp
  · exact fun x hx k h₁ h₃ => hWj x hx k h₁ (by omega)

end ChaosF.S7
