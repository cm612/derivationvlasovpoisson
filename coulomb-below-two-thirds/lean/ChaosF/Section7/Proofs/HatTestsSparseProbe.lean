module

public import ChaosF.Section7.Proofs.HatTestsDisjointTriples
public import ChaosF.Section7.Proofs.ArrProbeCount

/-! # Factorial probability for translated fine pairs carrying a third mark -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_sparse_probe (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (K₀ : ℝ) (hK₀ : K₀ ≤ 1) (hsmallRow : (4320*max 0 (Bs 1))*K₀ ≤ 1/4)
      (hΓ : 250/gz 2 N ≤ 1)
      (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
      (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L) ≤ scRf N/2)
      (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L ≤ scBf N/4)
      (D : ℝ) (hD : 0 ≤ D)
      (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
      (hprob : ∀ w, IsProbabilityMeasure (F.offLaw N L.I.a w))
      (hgB : ∀ w ξ, ENNReal.ofReal (F.offDens N L.I.a w ξ) ≤ ENNReal.ofReal D)
      (hu : ∀ w ξ, 1 < ‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a w ξ) = 0)
      (hunit : ∀ w, F.offLaw N L.I.a w {ξ | 1 < ‖ξ‖} = 0)
      (V : Set (Fin 3 → Phase)) (hV : MeasurableSet V) (v : ℝ) (hv : 0 ≤ v)
      (hVmass : (Measure.pi fun _ : Fin 3 => F.hatLaw N L.I.a) V ≤ ENNReal.ofReal v)
      (aux : (Config N × (Fin N → Pos)) → (Fin 3 → Fin N) → Prop)
      (hReg : ∀ q (w : Fin 3 → Fin N), (∀ i, ‖q.2 i‖ ≤ 1) → aux q w →
        hatRowOK F L K₀ q.1 (w 0) (w 1) →
        Fine F L false (shift q.1 q.2) (fun i j t => ypos F L false (shift q.1 q.2) i j t +
          if F.mult L.I.a (shift q.1 q.2) i j = 0 then 0 else Qhat F L χ q.1 (shift q.1 q.2) i j t)
          1 r (Icc L.I.b L.T') (w 0) (w 1) →
        (fun j => q.1 (w j)) ∈ V),
      ∀ k : ℕ,
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      let C := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
      curJointLaw F N L.I.a {q | ∃ M : Fin k → Fin 3 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, aux q (M e) ∧ hatRowOK F L K₀ q.1 (M e 0) (M e 1) ∧
        Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
          if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
          1 r (Icc L.I.b L.T') (M e 0) (M e 1)} ≤
        ENNReal.ofReal (((N:ℝ)^3*C*(r/scRf N)^2*v)^k/k.factorial) := by
  obtain ⟨K,hK,H⟩ := hat_tests_disjoint_triples Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N L χ P hP Bs T pad cf hχ h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    r hr hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV
    D hD hhat hprob hgB hu hunit V hV v hv hVmass aux hReg k Z C
  let Ω := Config N × (Fin N → Pos)
  let μ := curJointLaw F N L.I.a
  let W (w : Fin (1+2) → Fin N) := {q : Ω | aux q w ∧ hatRowOK F L K₀ q.1 (w 0) (w 1) ∧
    Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
      if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
      1 r (Icc L.I.b L.T') (w 0) (w 1)}
  let x := C*(r/scRf N)^2*v
  have hx : 0 ≤ x := by unfold x C; positivity
  have hfixed (M : Fin k → Fin (1+2) → Fin N) (hM : Function.Injective (Function.uncurry M)) :
      μ (⋂ e, W (M e)) ≤ (ENNReal.ofReal x)^k := by
    have H' := H L χ P hP Bs T pad cf hχ h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
      M hM r hr hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV
      D hD hhat hprob hgB hu hunit V hV v hv hVmass aux (fun q e => hReg q (M e))
    refine (measure_mono ?_).trans H'
    exact fun q hq e => mem_iInter.mp hq e
  have hcount := arr_probe_count μ W (ENNReal.ofReal x) hfixed
  change μ {q | ∃ M : Fin k → Fin (1+2) → Fin N, Function.Injective (Function.uncurry M) ∧ ∀ e, q ∈ W (M e)} ≤ _
  refine hcount.trans_eq ?_
  rw [show (1+2 : ℕ) = 3 by rfl, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) 3),
    ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 3) hx),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos k),ENNReal.ofReal_natCast]
  congr 3
  unfold x
  ring

end ChaosF.Proofs
