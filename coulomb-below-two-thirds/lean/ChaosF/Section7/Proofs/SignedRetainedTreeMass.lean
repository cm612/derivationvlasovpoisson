module
public import ChaosF.Section7.Proofs.SignedTypedPlacement
public import ChaosF.Section7.Proofs.SignedRepeatedTupleEvent

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The whole retained tree has the product leaf mass on one event
working for all survivor masks and bounded placement coefficients. -/
theorem signed_retained_tree_mass_good {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (n : ℕ) (hn : 1 ≤ n) (parent : Fin m → Fin (m+1))
    (hp : ∀ j, (parent j).val < j.val+1) (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool) :
    let ν := Measure.pi fun _ : Fin N => μ
    let M := ∏ j, signedEdgeCost N A K Cf cf (kind j)
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      let f := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
      (∑ t : Fin (m+1) → Fin N, if Function.Injective t then
        w t*(∏ j, f j (t (parent j)) (t j.succ)) else 0) ≤
        2*Real.exp 1*((N:ℝ)^(m+1)*M)+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m) := by
  classical
  let f := fun j => signedEdgeKernel F L A Cf (kind j)
  let q := fun (z : Fin (m+1) → Phase) => ∏ j, f j (z (parent j)) (z j.succ)
  let M := fun j => signedEdgeCost N A K Cf cf (kind j)
  have hM (j) : 0 ≤ M j := signed_edge_cost_nonneg L P Bs T pad Cf cf A K h hA hK (kind j)
  have hcap (z) : 0≤q z ∧ q z≤1 := by
    refine ⟨Finset.prod_nonneg (fun j _ => (signed_edge_kernel_cap F L A Cf _ _ _).1),?_⟩
    unfold q
    calc
      _ ≤ ∏ _j : Fin m, (1:ℝ) := Finset.prod_le_prod₀
        (fun j _ => (signed_edge_kernel_cap F L A Cf _ _ _).1)
        (fun j _ => (signed_edge_kernel_cap F L A Cf _ _ _).2)
      _ = _ := by simp
  have hf (j) := signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL) (kind j)
  have hq : Measurable q := by
    apply Finset.measurable_prod
    intro j _
    change Measurable (Function.uncurry (f j) ∘ fun z : Fin (m+1) → Phase => (z (parent j),z j.succ))
    exact (hf j).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hfactor (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
      (t : Fin (m+1) → Fin N) :
      (∏ j, if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j))
        else signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ)) ≤ q (Z ∘ t) := by
    unfold q
    apply Finset.prod_le_prod₀
    · intro j _
      have h₀ := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h (signed_suffix_subset hL)
        Z S hS hΛ (kind j)).1
      split_ifs <;> apply h₀
    · intro j _
      split_ifs
      · exact (signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA
          Z S hS (kind j) (t j.succ) (t (parent j))).trans_eq
            (signed_edge_kernel_symm F L A Cf (kind j) _ _)
      · exact signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA
          Z S hS (kind j) (t (parent j)) (t j.succ)
  have hmean : (∫ z, q z*1 ∂(Measure.pi fun _ : Fin (m+1) => μ))≤∏ j, M j := by
    have hm := signed_tree_test_mean μ parent hp f hf (fun _ => 1) M (fun _ => zero_le_one)
      hM (fun j => signed_edge_kernel_cap F L A Cf (kind j))
      (fun j z => signed_edge_kernel_mean L P Bs T pad Cf cf A h hpad
        (signed_suffix_subset hL) hsmall hscale hA μ K hK hμ (kind j) z) MeasurableSet.univ
    simpa only [signedTreeTest,mem_univ,if_true,mul_one,measure_univ,ENNReal.toReal_one,one_mul,q] using hm
  simpa only [mul_one,M] using signed_repeated_tuple_event L P Bs T pad Cf cf A Λ h hL hpad hA hΛ
    μ n hn parent hp kind swap (fun _ => 1) q measurable_const hq 1 (∏ j, M j)
    zero_le_one (Finset.prod_nonneg fun j _ => hM j) (fun _ => ⟨zero_le_one,le_rfl⟩) hcap hfactor hmean

end ChaosF.S7
