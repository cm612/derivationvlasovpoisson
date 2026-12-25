module
public import ChaosF.Section7.Proofs.SignedMixedRetainedTreeEvent

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- Simultaneous mixed repeated-source tests on one retained tree. -/
theorem signed_mixed_retained_tree_events {ι : Type*} [Fintype ι] {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (g : ι → (Fin (m+1) → Phase) → ℝ) (hg : ∀ k, Measurable (g k))
    (G M : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hcap : ∀ k z, 0 ≤ g k z ∧ g k z ≤ G)
    (hmean : ∀ k, (∫ z, (∏ j : Fin m, signedMixedEdge F L A Cf (kind j) (z (parent j)) (z j.succ))*g k z
      ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤ M) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ (Fintype.card ι:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ k : ι,
      let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
      (∑ t : Fin (m+1) → Fin N, if Function.Injective t then
        w t*(∏ j : Fin m, K j (t (parent j)) (t j.succ))*g k (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^(m+1)*M)+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m*G) := by
  classical
  let ν := Measure.pi fun _ : Fin N => μ
  have he (k : ι) := signed_mixed_retained_tree_event L P Bs T pad Cf cf A Λ h hL hpad hA hΛ ha hW
    μ n hn parent hp kind swap (g k) (hg k) G M hG hM (hcap k) (hmean k)
  choose E hE hP hT using he
  let Q := ⋂ k, E k
  have hQc : Qᶜ = ⋃ k, (E k)ᶜ := by ext z; simp [Q]
  refine ⟨Q,MeasurableSet.iInter hE,?_,?_⟩
  · rw [hQc]
    calc
      _ ≤ ∑ k, ν ((E k)ᶜ) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : ι, ENNReal.ofReal (Real.exp (-(n:ℝ))) := Finset.sum_le_sum fun k _ => hP k
      _ = _ := by simp [nsmul_eq_mul]
  · intro Z hZ S hS w hw k
    exact hT k Z (mem_iInter.mp hZ k) S hS w hw

end ChaosF.S7
