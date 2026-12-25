module
public import ChaosF.Section7.Proofs.SignedOuterAdaptiveNear
public import ChaosF.Section7.Proofs.SignedAdaptiveNearBudgetScale
public import ChaosF.Section7.Proofs.SignedAdaptiveScaledThresholds
public import ChaosF.Section7.Proofs.SignedNearObjectiveUnits

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1500000 in
/-- The three physical, weighted near costs of a retained tree on an
outer restart. Only its ordinary tree mass, not the trimmed geometry
or concentration parameters, is required from the caller. -/
theorem signed_outer_physical_near_tree (T pad Cf cf K a CΛ Cm : ℝ)
    (hCf : 0≤Cf) (hK : 0≤K) (ha₀ : 0<a) (hCΛ : 0≤CΛ) (hCm : 0≤Cm)
    (mΛ m mM : ℕ) :
    ∃ C u₀ : ℝ, 0<C ∧ 0<u₀ ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀≤N) (hN : 16≤N) (hCfN : Cf≤N)
      (hOuter : L.Outer) (hε : 0<F.E.ε N)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (A Λ : ℝ) (hA : 0≤A) (hΛ : 1≤Λ) (hΛU : Λ≤CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N≤pad/2) (hτsmall : Cf*scTau N^2≤1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N)≤(4*scUv N)/4)
      (hhsmall : Cf*L.I.h^2≤1/24)
      (parent : Fin m → Fin (m+1)) (hpTree : ∀ j, (parent j).val < j.val+1)
      (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
      (hKtree : ∀ (S : Finset (Fin N)) j i k,
        Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (kind j) i k)))
      (ha : L.I.a∈paddedWindow F.E.T pad)
      (hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
      (hh₀ : L.I.h≤u₀) (hh₁ : L.I.h≤1),
      let Bp := charge N/scRf N^2
      let ℓ := logScale N
      let p := T0 L
      let Γ := scGam N
      let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))
      ∀ W₀ : ℝ, (N:ℝ)*scTau N^5*ff N ≤ W₀ → Bp*M₀≤Cm*ℓ^mM*W₀ →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-
        outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) w
      let X := fun z => (Metric.closedBall (0:Phase) (N:ℝ)).indicator (signedKernelImpulse F L U₀ z)
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, (∀ i, ‖Z i‖≤(N:ℝ)) → ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          ∃ Q : Set Phase, MeasurableSet Q ∧
            let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
            let f := fun j i k => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) k i
              else signedRetainedEdge (F:=F) L A Z S (kind j) i k
            let w := fun t : Fin (m+1) → Fin N => ∏ j, f j (t (parent j)) (t j.succ)
            let Y := fun t => ∑ j∈Finset.univ \ Finset.univ.image t,
              (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)
            let Flag := fun t => ∑ j∈Finset.univ \ Finset.univ.image t, if p < ‖X (Z (t 0)) (Z j)‖ then p else 0
            let Wt := fun t => if Z (t 0)∈Q then 0 else w t
            Bp*Γ^2*(∑ t∈I, if Z (t 0)∈Q then w t else 0)≤W₀ ∧
            Bp*(∑ t∈I, Wt t*‖Y t‖) ≤ C*ℓ^(mM+3)*W₀*L.sq ∧
            Bp*(∑ t∈I, Wt t*signedHuber p ‖(2:ℝ) • Y t‖) ≤ C*ℓ^(mM+3)*W₀*L.sq^2 ∧
            p*(Bp*(∑ t∈I, Wt t*Flag t)) ≤ C*ℓ^(mM+3)*W₀*L.sq^2 := by
  classical
  obtain ⟨C₀,u₀,Aₙ,hC₀,hu₀,hAₙ,hOuterNear⟩ := signed_outer_adaptive_near T pad Cf cf K a CΛ
    hCf hK ha₀ hCΛ mΛ
  let Cj := 6/(Real.log 2)^2
  let c := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
  have hCj : 0≤Cj := by unfold Cj; positivity
  have hc : 0≤c := by
    unfold c
    have hM := coarseMassK_nonneg Cf cf hCf
    positivity
  let Co := (2:ℝ)^(m+5)*(32+32*K*C₀)
  let C := Co*(93312*Cm+2)
  have hCo : 0<Co := by unfold Co; positivity
  have hC : 0<C := by unfold C; positivity
  obtain ⟨N₀,hScale⟩ := signed_adaptive_near_budget_scale Aₙ CΛ Cj c Cm hAₙ.le hCΛ hCj hc hCm mΛ m mM
  refine ⟨C,u₀,hC,hu₀,N₀,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ A Λ hA hΛ hΛU hL
    hpad hτsmall hscale hhsmall parent hpTree kind swap hKtree ha hWin hh₀ hh₁
  dsimp only
  intro W₀ hW₀ hM
  let x : ℝ := N
  let b := signedNearRadius N
  let k₀ := (Nat.log 2 N).succ
  let v := 2*k₀+3
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let Bp := charge N/scRf N^2
  let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))
  let ℓ := logScale N
  let p := T0 L
  let Γ := scGam N
  let δ := ((x^4)⁻¹)
  have hx : 1≤x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast (show 1≤N by omega)
  have hx₀ : 0<x := by linarith
  have hBp : 0<Bp := by unfold Bp charge scRf powScale; positivity
  have hM₀ : 0≤M₀ := by
    unfold M₀
    have hm : 0≤∏ j, signedEdgeCost N A K Cf cf (kind j) :=
      Finset.prod_nonneg fun j _ => signed_edge_cost_nonneg L P Bs T pad Cf cf A K h hA hK (kind j)
    positivity
  have hΓ : 1≤Γ := by
    change 1≤x^(108819*eta)
    exact Real.one_le_rpow hx (by norm_num [eta])
  obtain ⟨_,_,hJ⟩ := signed_actual_near_dyadics L hOuter hN Cf hCf hCfN
  have hJ' : (J.card:ℝ)≤Cj*ℓ^2 := hJ.trans_eq (by unfold Cj; ring)
  obtain ⟨pc,n,t,hpc,hpcP,hn,ht,hnP,htP,hNear⟩ :=
    hOuterNear L χ hχ P Bs h hN hCfN hOuter hε μ hμ A Λ hA hΛ hΛU hL
      hpad hτsmall hscale hhsmall parent hpTree kind swap hKtree ha hWin hh₀ hh₁
  have hpc₀ : (0:ℝ)<pc := by exact_mod_cast hpc
  have hpc₁ : (1:ℝ)≤pc := by exact_mod_cast hpc
  have hΛ₀ : 0≤Λ := by linarith
  obtain ⟨hW,hB,hMass,hTube,hD,hWt,hWup,hCut,hS₃,hS₁,hS₂⟩ :=
    hScale hN₀ h.two L hOuter Λ J.card n pc t M₀ W₀ hΛ₀ hΛU (Nat.cast_nonneg _) hJ'
      (Nat.cast_nonneg _) hnP hpc₀ hpcP hpc₁ ht.le htP hM₀ hM hW₀
  let I := ((m:ℝ)+1)^2*Λ^m
  let D := 2*(n:ℝ)*(m+1)*(((m:ℝ)+1)*Λ^m)/(pc:ℝ)
  let W := 93312*M₀+2*(n:ℝ)*I+W₀/Bp
  let B := 2*D+1
  let H := 3200*((J.card:ℝ)+1)*(c+1)
  let V := H^2*(charge N*L.I.h*W*(W*L.I.h*b^2+B))
  let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*charge N*(c*L.I.h)*b+B*p))*t)/3
  have hh : 0<L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hq : 0<charge N := by unfold charge; positivity
  have hb : 0≤b := Real.rpow_nonneg hx₀.le _
  have hAq : L.sq^2=charge N*L.I.h := Real.sq_sqrt (mul_nonneg hq.le hh.le)
  obtain ⟨hV,hE,hRate,hE₁,hE₂⟩ := signed_adaptive_scaled_thresholds J.card c (charge N)
    L.I.h W B b L.sq Γ Bp t (Nat.cast_nonneg _) hc hq hh hW hB hb (Real.sqrt_nonneg _)
    hΓ hBp ht.le hAq hS₁ hS₂ hS₃
  have hMass' : M₀+2*(n:ℝ)*(m+1)*(((m:ℝ)+1)*Λ^m)≤W := hMass
  have hRate' : 4*(J.card:ℝ)^2*(1600^2*charge N*(c*L.I.h)*W*(W*(c*L.I.h)*b^2+B))≤V := hRate
  obtain ⟨G,hG,hGB⟩ := hNear W B V hW.le hB.le hV hRate' hMass' hTube hD
  refine ⟨G,hG,?_⟩
  intro Z hZG hBox S hS
  obtain ⟨Q,hQ,hCut',h₁,h₂,h₃⟩ := hGB Z hZG hBox S hS
  obtain ⟨h₁',h₂',h₃'⟩ := signed_near_objective_units L hOuter h.two K C₀ Bp W E hK hC₀ hBp hW.le hE
    hE₁ hE₂ _ _ _ h₁ h₂ h₃
  have hLS : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hmul₁ : Co*ℓ^3*(Bp*W)*L.sq ≤ C*ℓ^(mM+3)*W₀*L.sq := by
    calc
      _ ≤ Co*ℓ^3*((93312*Cm+2)*ℓ^mM*W₀)*L.sq := by
        have hℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
        gcongr
      _ = _ := by unfold C; rw [pow_add]; ring
  have hmul₂ : Co*ℓ^3*(Bp*W)*L.sq^2 ≤ C*ℓ^(mM+3)*W₀*L.sq^2 := by
    calc
      _ ≤ Co*ℓ^3*((93312*Cm+2)*ℓ^mM*W₀)*L.sq^2 := by
        have hℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
        gcongr
      _ = _ := by unfold C; rw [pow_add]; ring
  refine ⟨Q,hQ,?_,h₁'.trans hmul₁,h₂'.trans hmul₂,h₃'.trans hmul₂⟩
  · exact (mul_le_mul_of_nonneg_left hCut' (by positivity : 0≤Bp*Γ^2)).trans
      ((by rw [mul_comm Bp (Γ^2)]; exact hCut) : Bp*Γ^2*((J.card:ℝ)*(2*(pc:ℝ)*D))≤W₀)

end ChaosF.S7
