module
public import ChaosF.Section7.Proofs.SignedFirstRepeatedRawBudget

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1800000 in
/-- The actual four repeated-source terms of the first placement,
with their physical mass and a uniform logarithmic overhead. -/
theorem signed_first_repeated_physical_event (T pad Cf cf A K Dg : ℝ)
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
    let W₀ := (N:ℝ)*scTau N^3
    (n:ℝ)*Λ^2*scGam N^2*Bp ≤ W₀ →
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let X := fun x y => signedKernelImpulse F L B x y
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ  ≤  4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
      let w := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
          signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
      let R := fun (t : Fin 3 → Fin N) (s : Fin 3) => (∑ j ∈ (Finset.univ.image t).erase (t s), min (T0 L) ‖X (Z (t s)) (Z j)‖)
      Bp*(∑ t∈I, w t*(R t 0+R t 2)) ≤ C₀*logScale N^6*W₀*L.sq := by
  obtain ⟨C,hC,hRaw⟩ := signed_first_repeated_raw_budget T pad Cf cf A K Dg hCf hA₀ hK hDg
  refine ⟨C+72,by linarith,?_⟩
  intro F N L χ hχ P Bs h Λ δ hL hΛ hpad hA ha hW hsmall hτsmall hscale
    hδ hδR he hh hd b hb k hk hR hR₁ l hl μ hprob hμ hOuter hb₀ n hn hk' hl' hδ'
  dsimp only
  intro hBudget
  obtain ⟨G,hG,hP,hCost⟩ := hRaw L χ hχ P Bs h hL hΛ hpad hA ha hW hsmall hτsmall hscale
    hδ hδR he hh hd b hb k hk hR hR₁ l hl μ hμ hOuter hb₀ n hn hk' hl' hδ'
  refine ⟨G,hG,hP,?_⟩
  intro Z hZ S hS
  let W := (N:ℝ)*scTau N^3
  let ℓ := logScale N
  let q := charge N
  let τ := scTau N
  let Bp := charge N/scRf N^2
  let γ := scGam N
  let x : ℝ := N
  have hN : 1 ≤ N := by have := h.two; omega
  have hx : 1 ≤ x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast hN
  have hx₀ : 0 < x := by linarith
  have hq : 0 < q := by unfold q charge; positivity
  have hτ : 0 < τ := by unfold τ scTau powScale; positivity
  have hgg : gg N ≤ 1 := by
    unfold gg charge scTau scRf powScale
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀,←Real.rpow_sub hx₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [eta])
  have hg : 0 < gg N := by unfold gg scRf powScale; positivity
  have hΓ : 1 ≤ γ := Real.one_le_rpow hx (by norm_num [eta])
  have hΓ₀ : 0 ≤ γ := by linarith
  have hΓ₂ : γ ≤ γ^2 := by nlinarith [mul_nonneg hΓ₀ (sub_nonneg.mpr hΓ)]
  have hLs : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hW₀ : 0 ≤ W := by unfold W; positivity
  have hBp₀ : 0 ≤ Bp := by unfold Bp charge; positivity
  have hMargins := (signed_impulse_rate_margins L hOuter hN).2.2.2.2
  have hPow : x^(-0.01:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hqSq : γ*q ≤ τ*gg N*L.sq := ((div_le_iff₀ (by positivity : 0 < τ*gg N*L.sq)).mp
    (hMargins.trans hPow)).trans_eq (one_mul _)
  have hqL : q ≤ τ*L.sq := by
    calc
      _ ≤ γ*q := le_mul_of_one_le_left hq.le hΓ
      _ ≤ τ*gg N*L.sq := hqSq
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hτ.le hgg) hLs.le
  have hRawScale : (N:ℝ)*τ^2*q ≤ W*L.sq := by
    calc
      _ ≤ (N:ℝ)*τ^2*(τ*L.sq) := mul_le_mul_of_nonneg_left hqL (by positivity)
      _ = _ := by unfold W τ; ring
  have hTail : (n:ℝ)*Λ^2*Bp*T0 L ≤ W*L.sq := by
    calc
      _ = ((n:ℝ)*Λ^2*γ*Bp)*L.sq := by unfold T0 γ; ring
      _ ≤ ((n:ℝ)*Λ^2*γ^2*Bp)*L.sq := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hBudget hLs.le
  have hRes := hCost Z hZ S hS
  refine hRes.trans ?_
  change C*ℓ^6*((N:ℝ)*τ^2*q)+72*((n:ℝ)*Λ^2*Bp*T0 L) ≤ (C+72)*ℓ^6*W*L.sq
  have hL6 : 1 ≤ ℓ^6 := one_le_pow₀ hℓ
  have hs := le_mul_of_one_le_left (mul_nonneg hW₀ hLs.le) hL6
  exact (add_le_add (mul_le_mul_of_nonneg_left hRawScale (by positivity))
    (mul_le_mul_of_nonneg_left (hTail.trans hs) (by norm_num : (0:ℝ)≤72))).trans_eq (by ring)

end ChaosF.S7
