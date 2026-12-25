module
public import ChaosF.Section7.Proofs.SignedFirstPhysicalNear
public import ChaosF.Section7.Proofs.SignedFirstRootReindex
public import ChaosF.Section7.Proofs.SignedRetainedTreeMass

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

/-- Actual retained weight of the first row, with either receiver at root. -/
noncomputable def signedFirstWeight {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (rev : Bool) (t : Fin 3 → Fin N) : ℝ :=
  ∏ j : Fin 2, if signedFirstSwap rev j then
    signedRetainedEdge (F:=F) L A Z S (signedFirstKind rev j) (t j.succ) (t (signedFirstParent rev j))
  else signedRetainedEdge (F:=F) L A Z S (signedFirstKind rev j) (t (signedFirstParent rev j)) (t j.succ)

theorem signed_first_weight_false {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (t : Fin 3 → Fin N) :
    signedFirstWeight (F:=F) L A Z S false t =
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) := by
  unfold signedFirstWeight
  rw [Fin.prod_univ_two]
  rfl

theorem signed_first_weight_true {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (t : Fin 3 → Fin N) :
    signedFirstWeight (F:=F) L A Z S true t =
      signedRetainedEdge (F:=F) L A Z S .suffix (t 1) (t 0)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2) := by
  unfold signedFirstWeight
  rw [Fin.prod_univ_two]
  rfl

set_option maxHeartbeats 1000000 in
/-- Retained first-row mass at the physical scale, on a single event for both
orientations and every survivor mask. -/
theorem signed_first_physical_mass_good (T pad Cf cf K a A CΛ : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha₀ : 0 < a) (hA : 0 ≤ A) (hCΛ : 0 ≤ CΛ)
    (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N)
      (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N) (hOuter : L.Outer)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4),
      let Bp := charge N/scRf N^2
      let W₀ := (N:ℝ)*scTau N^3
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          ∀ rev : Bool, Bp*(∑ t∈Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t),
            signedFirstWeight (F:=F) L A Z S rev t) ≤ C*logScale N^4*W₀ := by
  classical
  obtain ⟨Cm,hCm,hMass⟩ := signed_first_physical_mass A K Cf cf hA hK hCf
  obtain ⟨N₀,hConf⟩ := signed_repeated_physical_confidence a A CΛ ha₀ hCΛ mΛ
  refine ⟨Cm+18,by linarith,N₀,?_⟩
  intro F N L P Bs h hN₀ hOuter μ hprob hμ Λ hΛ hΛU hL hpad hτsmall hscale
  dsimp only
  let Bp := charge N/scRf N^2
  let W₀ := (N:ℝ)*scTau N^3
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let n := ⌈(a+4)*likelihoodScale N⌉₊
  have hnN : 1 ≤ N := by have := h.two; omega
  obtain ⟨hn,_,hnBudget,hnConf⟩ := hConf hN₀ hnN L hOuter Λ hΛ hΛU
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hΓ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast hnN) (by norm_num [eta])
  have hnb : Bp*((n:ℝ)*Λ^2) ≤ W₀ := by
    calc
      _ ≤ Bp*((n:ℝ)*Λ^2*scGam N^2) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΓ)) hBp
      _ = (n:ℝ)*Λ^2*scGam N^2*Bp := by ring
      _ ≤ W₀ := hnBudget
  obtain ⟨G,hG,hGprob,hBound⟩ := signed_retained_tree_mass_good L P Bs T pad Cf cf A Λ h hL hpad hA hΛ
    hτsmall hscale μ K hK hμ n hn (signedFirstParent false) (signed_first_parent_order false)
    (signedFirstKind false) (signedFirstSwap false)
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · refine hGprob.trans ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞)≤4)).trans ?_)
    simpa only [one_mul] using hnConf
  intro Z hZ S hS rev
  have hB := hBound Z hZ S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have h0 : (∑ t∈I, signedFirstWeight (F:=F) L A Z S false t) ≤
      2*Real.exp 1*((N:ℝ)^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (signedFirstKind false j)))+
        18*((n:ℝ)*Λ^2) := by
    simp only [I,Finset.sum_filter,signedFirstWeight]
    calc
      _ ≤ 2*Real.exp 1*((N:ℝ)^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (signedFirstKind false j)))+
          2*(n:ℝ)*3*(3*Λ^2) := by simpa only [one_mul, show (2:ℕ)+1=3 by decide, show (↑(2:ℕ):ℝ)+1=3 by norm_num] using hB
      _ = _ := by ring
  have hM := (hMass N h.two).1
  have hlog : 1 ≤ logScale N := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hW : 0 ≤ W₀ := by unfold W₀ scTau powScale; positivity
  have h0' : Bp*(∑ t∈I, signedFirstWeight (F:=F) L A Z S false t) ≤ (Cm+18)*logScale N^4*W₀ := by
    calc
      _ ≤ Bp*(2*Real.exp 1*((N:ℝ)^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (signedFirstKind false j)))+
          18*((n:ℝ)*Λ^2)) := mul_le_mul_of_nonneg_left h0 hBp
      _ = Bp*(2*Real.exp 1*(N:ℝ)^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (signedFirstKind false j)))+
          18*(Bp*((n:ℝ)*Λ^2)) := by ring
      _ ≤ Cm*logScale N^4*W₀+18*W₀ := add_le_add hM (mul_le_mul_of_nonneg_left hnb (by norm_num))
      _ ≤ _ := by
        have hu := le_mul_of_one_le_left hW (one_le_pow₀ hlog : 1 ≤ logScale N^4)
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤18))).trans_eq (by ring)
  change Bp*(∑ t∈I, signedFirstWeight (F:=F) L A Z S rev t) ≤ _
  cases rev
  · exact h0'
  · have hRe := signed_first_root_reindex (F:=F) L A Z S (fun _ _ => 1)
    dsimp only at hRe
    simp only [mul_one,←signed_first_weight_false,←signed_first_weight_true] at hRe
    change (∑ t∈I, signedFirstWeight (F:=F) L A Z S false t) =
      ∑ t∈I, signedFirstWeight (F:=F) L A Z S true t at hRe
    rw [←hRe]
    exact h0'

end ChaosF.S7
