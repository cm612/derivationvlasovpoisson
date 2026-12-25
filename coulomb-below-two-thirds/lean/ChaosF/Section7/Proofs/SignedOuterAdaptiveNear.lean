module
public import ChaosF.Section7.Proofs.SignedAdaptiveNearPlacement
public import ChaosF.Section7.Proofs.SignedAdaptiveNearProbability
public import ChaosF.Section7.Proofs.SignedActualNearMesh
public import ChaosF.Section7.Proofs.SignedActualGridEntropy
public import ChaosF.Section7.Proofs.SignedNearConcentrationParameters

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1500000 in
/-- Instantiate the adaptive near-placement event at the physical
outer restart scales. The numerical envelope budgets are supplied
separately, while all mesh and confidence parameters are chosen here. -/
theorem signed_outer_adaptive_near (T pad Cf cf K a CΛ : ℝ)
    (hCf : 0≤Cf) (hK : 0≤K) (ha₀ : 0<a) (hCΛ : 0≤CΛ) (mΛ : ℕ) :
    ∃ C u₀ Aₙ : ℝ, 0≤C ∧ 0<u₀ ∧ 0<Aₙ ∧
    ∀ {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN : 16≤N) (hCfN : Cf≤N)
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
      let P₀ := pPlus L.I.h N
      let L₀ := logScale N
      ∃ pc n : ℕ, ∃ t : ℝ, 0<pc ∧ P₀≤pc ∧ 1≤n ∧ 0<t ∧
      (n:ℝ)≤Aₙ*P₀*L₀^(mΛ+4) ∧ t≤Aₙ*P₀*L₀^(mΛ+4) ∧
      let b := signedNearRadius N
      let k₀ := (Nat.log 2 N).succ
      let v := 2*k₀+3
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      let p := T0 L
      let D := 2*(n:ℝ)*(m+1)*(((m:ℝ)+1)*Λ^m)/(pc:ℝ)
      let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))
      let δ := ENNReal.ofReal (((N:ℝ)^4)⁻¹)
      ∀ W B V : ℝ, 0≤W → 0≤B → 0<V →
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B))≤V →
      M₀+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m)≤W →
      93312*M₀≤W → 2*D≤B →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun z => (Metric.closedBall (0:Phase) (N:ℝ)).indicator (signedKernelImpulse F L U₀ z)
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
        let M₁ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ)
        let M₂ := (2:ℝ≥0∞)^(m+5)*(ENNReal.ofReal (W*(2*σ^2)+(2*p)*E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p)^2)*δ)
        let M₃ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(σ^2/p)+E)+
            ENNReal.ofReal (W*((N:ℝ)*p))*δ)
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
            (∑ t∈I, if Z (t 0)∈Q then w t else 0) ≤ (J.card:ℝ)*(2*(pc:ℝ)*D) ∧
            ENNReal.ofReal (∑ t∈I, Wt t*‖Y t‖) ≤ M₁ ∧
            ENNReal.ofReal (∑ t∈I, Wt t*signedHuber p ‖(2:ℝ) • Y t‖) ≤ M₂ ∧
            ENNReal.ofReal (∑ t∈I, Wt t*Flag t) ≤ M₃ := by
  classical
  let Kg := 18+Real.log ((4*Real.exp (1+Cf)+5)^6+1)
  let Kj := 6/(Real.log 2)^2
  let Cg := 1+Kg+Kj
  have hKg : 0≤Kg := by
    unfold Kg
    have hl : 0≤Real.log ((4*Real.exp (1+Cf)+5)^6+1) := Real.log_nonneg (by
      linarith [sq_nonneg ((4*Real.exp (1+Cf)+5)^3)])
    linarith
  have hKj : 0≤Kj := by unfold Kj; positivity
  obtain ⟨C,u₀,hC,hu₀,hAdaptive⟩ := signed_adaptive_near_placement_event T pad Cf cf
  obtain ⟨Aₙ,hAₙ,hParams⟩ := signed_near_concentration_parameters (a+1) Cg CΛ (by linarith)
    (by unfold Cg; positivity) hCΛ mΛ
  refine ⟨C,u₀,Aₙ,hC,hu₀,hAₙ,?_⟩
  intro F N m L χ hχ P Bs h hN hCfN hOuter hε μ hprob hμ A Λ hA hΛ hΛU hL
    hpad hτsmall hscale hhsmall parent hpTree kind swap hKtree ha hWin hh₀ hh₁
  let x : ℝ := N
  let k₀ := (Nat.log 2 N).succ
  let v := 2*k₀+3
  let b := signedNearRadius N
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let δg := 1/(2*Real.exp (1+Cf)*x^2)
  let tests := signedPhaseGrid δg x x
  let H₁ := Real.log ((tests.card:ℝ)+1)
  let H₂ := Real.log (x+1)
  let P₀ := pPlus L.I.h N
  let L₀ := logScale N
  have hx : 1≤x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast (show 1≤N by omega)
  have hx₀ : 0<x := by linarith
  have hP₀ := signed_outer_likelihood_le_pPlus L hOuter (show 1≤N by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N h.two
  obtain ⟨hk,hv,hJ⟩ := signed_actual_near_dyadics L hOuter hN Cf hCf hCfN
  have hJ' : (J.card:ℝ) ≤ Cg*L₀^2 := by
    have he : 6*(L₀/Real.log 2)^2=Kj*L₀^2 := by unfold Kj; ring
    exact hJ.trans (he.le.trans (mul_le_mul_of_nonneg_right (by unfold Cg; linarith) (sq_nonneg _)))
  have hH₁ : 0≤H₁ := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) tests.card])
  have hH₂ : 0≤H₂ := Real.log_nonneg (by linarith)
  have hH₁' : H₁≤Cg*L₀ := (signed_actual_grid_entropy Cf h.two).trans
    (mul_le_mul_of_nonneg_right (by unfold Cg; linarith) (by linarith))
  have hH₂' : H₂≤Cg*L₀ := by
    refine (show H₂≤L₀ from ?_).trans (le_mul_of_one_le_left (by linarith) (by unfold Cg; linarith))
    unfold H₂ L₀ logScale RepulsiveChaos.logScale
    exact Real.log_le_log (by positivity) (by linarith)
  obtain ⟨pc,ps,n,t,hpc,hpcP,hps,hn,ht,hnEnt,htEnt,hnP,htP⟩ := hParams P₀ L₀ Λ H₁ H₂
    J.card (hP₀.1.trans hP₀.2) hlog (by linarith) hΛU (Nat.cast_nonneg _) hJ' hH₁ hH₁' hH₂ hH₂'
  obtain ⟨hd,hd₁,hdh,hb,_,_⟩ := signed_near_scale_bounds L hOuter hN
  obtain ⟨hδg,hMesh⟩ := signed_actual_near_mesh (show 1≤N by omega) L hOuter Cf
  have hp : 0<T0 L := by
    have hh := hd.trans_le hdh
    unfold T0 scGam powScale Restart.sq charge
    positivity
  have hg : ∀ j∈J, 0<r j.1 ∧ 0<j.2 ∧ r j.1≤L.I.h*j.2 ∧
      Real.exp (1+Cf)*δg≤3*r j.1 ∧ Real.exp (1+Cf)*δg≤3*j.2 := by
    intro j hj
    obtain ⟨hr,hu,hrU,hδr,hδU⟩ := hMesh j.1 (Finset.mem_sigma.mp hj).1 j.2 (Finset.mem_sigma.mp hj).2
    exact ⟨hr,hu,hrU,by linarith,by linarith⟩
  let δ := ENNReal.ofReal ((x^4)⁻¹)
  have hδ₁ : δ≠0 := (ENNReal.ofReal_pos.mpr (by positivity : 0<(x^4)⁻¹)).ne'
  have hδ₂ : δ≠∞ := ENNReal.ofReal_ne_top
  refine ⟨pc,n,t,hpc,hpcP,hn,ht,hnP,htP,?_⟩
  dsimp only
  intro W B V hW hB hV hRate hMass hTube hD
  obtain ⟨G,hG,hGp,hGbounds⟩ := hAdaptive L χ hχ P Bs h hL b hb hε hd μ K hK hμ x k₀ hk (fun _ => v) hv hhsmall hx₀.le
    A Λ hA hΛ hL hpad hτsmall hscale parent hpTree kind swap hKtree n pc ps hn hpc δg hδg
    ha hWin hd₁ hdh hh₀ hh₁ W B (T0 L) V t hW hB hp hV ht hRate hg hMass hTube hD δ hδ₁ hδ₂
  have hbP := signed_adaptive_near_probability J tests pc ps n t a L hOuter (show 1≤N by omega) ha₀.le
    hnEnt htEnt
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · change (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale N))
    rw [one_mul]
    simp only [Fintype.card_fun,Fintype.card_coe] at hGp hbP
    exact hGp.trans hbP
  · intro Z hZG hBox S hS
    have hs' : (Sᶜ.card:ℝ)≤ps := hS.missing.trans
      ((mul_le_mul_of_nonneg_left hP₀.2 (by linarith)).trans hps)
    exact hGbounds Z hZG hBox S hS (by exact_mod_cast hs')

end ChaosF.S7
