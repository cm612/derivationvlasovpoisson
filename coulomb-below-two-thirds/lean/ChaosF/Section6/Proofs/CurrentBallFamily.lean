module
public import ChaosF.Section6.Proofs.CurrentRootBallEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- One measurable event for all time-radius grid tests, and all
sampled centres. Its probability pays exactly the finite grid size. -/
theorem current_ball_family {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (S Y : Finset ℝ) (hS : ∀ t∈S,t∈Icc L.I.a L.I.b) (hY : ∀ y∈Y,0<y)
    (m n : ℕ) (hn : 1≤n) :
    let A₀ := 16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))
    let θ := fun y=>2*Real.exp 1*((N:ℝ)^2*(A₀*(K*coarseMassK Cf cf*y^3)))+4*(n:ℝ)*m
    ∃ G : Set (Config N),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤(N:ℝ≥0∞)*(S.card:ℝ≥0∞)*(Y.card:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Zh∈G,∀ t∈S,∀ y∈Y,∀ k,∀ A : Finset (Fin N×Fin N),
        (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m) →
        (∀ a∈A,a.1≠a.2 ∧ a.1≠k ∧ a.2≠k ∧
          currentEncounter F L r U Cf (Zh a.1) (Zh a.2) ∧
          ‖(F.E.φ t L.I.a (Zh k)).1-(F.E.φ t L.I.a (Zh a.1)).1‖≤y) →
        (A.card:ℝ)≤θ y := by
  intro A₀ θ
  let tests := (S.product Y).product (Finset.univ : Finset (Fin N))
  have hTest (b : (ℝ×ℝ)×Fin N) (hb : b∈tests) :=
    current_root_ball_event L r U P Bs T pad Cf cf Λ hF hL hh hpad hr hU μ K hK hμ b.1.1
      (hS _ (Finset.mem_product.mp (Finset.mem_product.mp hb).1).1)
      b.1.2 (hY _ (Finset.mem_product.mp (Finset.mem_product.mp hb).1).2) b.2 m n hn
  choose E hEm hEp hEg using hTest
  -- A dependent intersection is expressed over the finite subtype.
  let I := {b // b∈tests}
  let A : I→Set (Config N) := fun b=>E b.val b.property
  let G' := ⋂ b : I,A b
  have hG : MeasurableSet G' := MeasurableSet.iInter fun b=>hEm b.val b.property
  let ν := Measure.pi fun _ : Fin N=>μ
  refine ⟨G',hG,?_,?_⟩
  · rw [show G'ᶜ=⋃ b : I,(A b)ᶜ from by ext Z; simp [G']]
    calc
      _ ≤ ∑ b : I,ν (A b)ᶜ := measure_iUnion_fintype_le ν _
      _ ≤ ∑ _b : I,ENNReal.ofReal (Real.exp (-(n:ℝ))) := sum_le_sum fun b _=>hEp b.val b.property
      _ = _ := by simp [I,tests,Finset.card_product,nsmul_eq_mul,Nat.cast_mul]; ac_rfl
  · intro Zh hZh t ht y hy k U hinc hgood
    have hb : ((t,y),k)∈tests := Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht,hy⟩,Finset.mem_univ _⟩
    have hmem := Set.mem_iInter.mp hZh (⟨((t,y),k),hb⟩ : I)
    exact hEg ((t,y),k) hb Zh hmem U hinc hgood

end ChaosF.Proofs
