module

public import ChaosF.Section7.Proofs.HatTestsDisjointFine
public import ChaosF.Section7.Proofs.ArrProbeCount
public import ChaosF.Section7.Proofs.ArrProbeGlue

/-! # The factorial bound for a whole family of translated fine pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

def hatVisitBad {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (K₀ κ z U : ℝ) (k : ℕ) : Set (Config N × (Fin N → Pos)) :=
  {q | ∃ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧ ∀ e,
    hatRowOK F L K₀ q.1 (M e 0) (M e 1) ∧ spd F L false (shift q.1 q.2) (M e 0) (M e 1) ≤ 2*U ∧
    Fine F L false (shift q.1 q.2) (fun i j t => ypos F L false (shift q.1 q.2) i j t +
      if F.mult L.I.a (shift q.1 q.2) i j = 0 then 0 else Qhat F L χ q.1 (shift q.1 q.2) i j t)
      κ z (Icc L.I.b L.T') (M e 0) (M e 1)}

set_option maxHeartbeats 800000 in
theorem hat_tests_visit_probe (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (κ z : ℝ) (hκ : 0 < κ) (hz : 0 < z) (hrR : 2*(κ*z) ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (K₀ : ℝ) (hK₀ : K₀ ≤ 1) (hsmallRow : (4320*max 0 (Bs 1))*K₀ ≤ 1/4)
      (hΓ : 250/gz 2 N ≤ 1)
      (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
      (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L) ≤ scRf N/2)
      (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L ≤ scBf N/4)
      (hτpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/4)
      (U : ℝ) (hU : scBf N/4 ≤ U) (hsize : 20*scRf N ≤ scTau N*(5*U))
      (D A : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A)
      (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
      (hμ : F.hatLaw N L.I.a ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f L.I.a)
      (hprob : ∀ w, IsProbabilityMeasure (F.offLaw N L.I.a w))
      (hgB : ∀ w ξ, ENNReal.ofReal (F.offDens N L.I.a w ξ) ≤ ENNReal.ofReal D)
      (hu : ∀ w ξ, 1 < ‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a w ξ) = 0)
      (hunit : ∀ w, F.offLaw N L.I.a w {ξ | 1 < ‖ξ‖} = 0),
      ∀ k : ℕ,
      let C := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
      let C' := 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4
      curJointLaw F N L.I.a (hatVisitBad (F := F) L χ K₀ κ z U k) ≤
        ENNReal.ofReal ((C*C'*κ^2*((N:ℝ)^2*scTau N*z^2*U^4))^k / k.factorial) := by
  obtain ⟨K,hK,H⟩ := hat_tests_disjoint_fine Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N L χ P hP Bs T pad cf hχ h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    κ z hκ hz hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV hτpad hτsmall U hU hsize
    D A hD hA hhat hμ hprob hgB hu hunit k C C'
  let Ω := Config N × (Fin N → Pos)
  let μ := curJointLaw F N L.I.a
  let W (p : Fin (0+2) → Fin N) := {q : Ω |
    hatRowOK F L K₀ q.1 (p 0) (p 1) ∧ spd F L false (shift q.1 q.2) (p 0) (p 1) ≤ 2*U ∧
    Fine F L false (shift q.1 q.2) (fun i j t => ypos F L false (shift q.1 q.2) i j t +
      if F.mult L.I.a (shift q.1 q.2) i j = 0 then 0 else Qhat F L χ q.1 (shift q.1 q.2) i j t)
      κ z (Icc L.I.b L.T') (p 0) (p 1)}
  let x := C*C'*(scTau N*(κ*z)^2*U^4)
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity [coarseMassK_nonneg Cf cf hCf,hCf]
  have hx : 0 ≤ x := by unfold x; positivity
  have hfixed (M : Fin k → Fin (0+2) → Fin N) (hM : Function.Injective (Function.uncurry M)) :
      μ (⋂ e, W (M e)) ≤ (ENNReal.ofReal x)^k := by
    let M' : Fin k → Fin N × Fin N := fun e => (M e 0,M e 1)
    have hM' : IsMatching M' := by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have h' := @hM (a,0) (b,0) hab
          exact congrArg Sum.inl (congrArg Prod.fst h')
        | inr b =>
          have h' := @hM (a,0) (b,1) hab
          exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h'))
      | inr a =>
        cases b with
        | inl b =>
          have h' := @hM (a,1) (b,0) hab
          exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd h'))
        | inr b =>
          have h' := @hM (a,1) (b,1) hab
          exact congrArg Sum.inr (congrArg Prod.fst h')
    have H' := H L χ P hP Bs T pad cf hχ h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
      M' hM' (κ*z) (mul_pos hκ hz) hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV
      hτpad hτsmall U hU hsize D A hD hA hhat hμ hprob hgB hu hunit
    refine (measure_mono ?_).trans H'
    intro q hq e
    have he := mem_iInter.mp hq e
    exact ⟨he.1,he.2.1,by simpa only [Fine,one_mul,M'] using he.2.2⟩
  have hcount := arr_probe_count μ W (ENNReal.ofReal x) hfixed
  change μ (hatVisitBad (F := F) L χ K₀ κ z U k) ≤ _
  refine hcount.trans_eq ?_
  rw [show (0+2 : ℕ) = 2 by rfl, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) 2),
    ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 2) hx),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos k),ENNReal.ofReal_natCast]
  congr 3
  unfold x
  ring

end ChaosF.Proofs
