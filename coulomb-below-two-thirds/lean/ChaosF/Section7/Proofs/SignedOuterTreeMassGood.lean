module
public import ChaosF.Section7.Proofs.SignedRetainedTreeMass
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalConfidence

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- A retained directed tree at its physical leading mass. The
U-statistic tail is paid by the smallest of the signed-list mass scales. -/
theorem signed_outer_tree_mass_good (T pad Cf cf A K a CΛ Cm : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (ha : 0 < a) (hCΛ : 0 ≤ CΛ) (hCm : 0 ≤ Cm)
    (m mΛ mM : ℕ) :
    ∃ N₀ : ℕ, ∀ {F : Pred} {N : ℕ} (L : Restart N)
      (P : Prof) (Bs : ℕ → ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN : N₀ ≤ N)
      (hOuter : L.Outer) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ)
      (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2)
      (hs : Cf*scTau N^2 ≤ 1/8) (hv : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
      (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool),
      let Bp := charge N/scRf N^2
      ∀ W : ℝ, (N:ℝ)*scTau N^5*ff N ≤ W →
        Bp*(2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))) ≤
          Cm*logScale N^mM*W →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
          ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
            let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
            let f := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
              else signedRetainedEdge (F:=F) L A Z S (kind j) i l
            Bp*(∑ t∈I, ∏ j, f j (t (parent j)) (t j.succ)) ≤
              (Cm+2*((m:ℝ)+1)^2)*logScale N^mM*W := by
  classical
  obtain ⟨N₀,hConf⟩ := signed_repeated_confidence_at_smallest_mass a 0 (1+CΛ^m) ha (by positivity) (mΛ*m)
  refine ⟨N₀,?_⟩
  intro F N L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hprob hμ parent hp kind swap
  dsimp only
  intro W hMin hMass
  let Bp := charge N/scRf N^2
  let ℓ := logScale N
  let n := ⌈(a+4)*likelihoodScale N⌉₊
  let D := Λ^m
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hW : 0 ≤ W := (by unfold ff scTau scRf powScale; positivity : 0 ≤ (N:ℝ)*scTau N^5*ff N).trans hMin
  have hN₁ : 1 ≤ N := by have := h.two; omega
  have hD : 0 ≤ D := pow_nonneg hΛ _
  have hDU : 1+D ≤ (1+CΛ^m)*ℓ^(mΛ*m) := by
    have hd := pow_le_pow_left₀ hΛ hΛU m
    rw [mul_pow,←pow_mul] at hd
    unfold D at *
    have h1 : 1 ≤ ℓ^(mΛ*m) := one_le_pow₀ hℓ
    change 1+Λ^m ≤ (1+CΛ^m)*ℓ^(mΛ*m)
    rw [add_mul,one_mul]
    exact add_le_add h1 hd
  obtain ⟨hn,_,hB,hP⟩ := hConf hN hN₁ L hOuter (1+D) (by linarith) hDU
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hΓ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast hN₁) (by norm_num [eta])
  have hTail : Bp*((n:ℝ)*Λ^m) ≤ W := by
    have hD₂ : D ≤ (1+D)^2 := by nlinarith [sq_nonneg D]
    have hΓ₂ : 1 ≤ scGam N^2 := one_le_pow₀ hΓ
    calc
      _ ≤ Bp*((n:ℝ)*(1+D)^2*scGam N^2) := by
        change Bp*((n:ℝ)*D) ≤ _
        apply mul_le_mul_of_nonneg_left _ hBp
        calc
          _ ≤ (n:ℝ)*(1+D)^2 := mul_le_mul_of_nonneg_left hD₂ (Nat.cast_nonneg _)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hΓ₂
      _ = (n:ℝ)*(1+D)^2*scGam N^2*Bp := by ring
      _ ≤ _ := hB.trans hMin
  obtain ⟨G,hG,hGP,hGood⟩ := signed_retained_tree_mass_good L P Bs T pad Cf cf A Λ h hL hpad hA hΛ hs hv
    μ K hK hμ n hn parent hp kind swap
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · refine hGP.trans ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans ?_)
    simpa only [one_mul] using hP
  intro Z hZ S hS
  let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let f := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
    else signedRetainedEdge (F:=F) L A Z S (kind j) i l
  let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))
  let D₀ := 2*((m:ℝ)+1)^2
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hEvent := hGood Z hZ S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hMass' : (∑ t∈I, ∏ j, f j (t (parent j)) (t j.succ)) ≤ M₀+D₀*((n:ℝ)*Λ^m) := by
    calc
      _ ≤ 2*Real.exp 1*((N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j)))+
          2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m) := by
        simpa only [I,Finset.sum_filter,one_mul,f] using hEvent
      _ = _ := by unfold M₀ D₀; ring
  calc
    _ ≤ Bp*(M₀+D₀*((n:ℝ)*Λ^m)) := mul_le_mul_of_nonneg_left hMass' hBp
    _ = Bp*M₀+D₀*(Bp*((n:ℝ)*Λ^m)) := by ring
    _ ≤ Cm*ℓ^mM*W+D₀*W := add_le_add hMass (mul_le_mul_of_nonneg_left hTail hD₀)
    _ ≤ _ := by
      have hw := le_mul_of_one_le_left hW (one_le_pow₀ hℓ : 1 ≤ ℓ^mM)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hD₀)).trans_eq (by unfold D₀; ring)

end ChaosF.S7
